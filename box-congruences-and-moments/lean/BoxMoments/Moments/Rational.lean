module

public import BoxMoments.Polynomial.Clearing
public import BoxMoments.Counting.Endpoint
public import BoxMoments.Analysis.Partition
public import BoxMoments.Arithmetic.Necessity

/-!
# From partial coefficients to moments

The fibre bound is proved for arbitrary rational phases at unit
denominator inputs. A separate orientation hypothesis concerns the
signed subsums on each piece, uniformly in the target.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
  {d H : ι → ℕ} {a : ι → ℤ} {s : ι → Finset ℤ} {L : ι → ℝ}
  {C K ε : ℝ}

omit [DecidableEq ι] in
theorem weightMass_nonneg (s : ι → Finset α) (w : ι → α → ℂ) : 0 ≤ weightMass s w :=
  prod_nonneg fun _ _ => mass_nonneg _ _

omit [DecidableEq ι] in
theorem weightMass_absolute (s : ι → Finset α) (w : ι → α → ℂ) :
    weightMass s (fun i => absolute (w i)) = weightMass s w :=
  prod_congr rfl fun _ _ => mass_absolute _ _

theorem box_sites (hs : ∀ i, s i ⊆ interval (a i) (H i)) : box s ⊆ sites a H :=
  fun _ hx => mem_sites.mpr fun i => hs i (mem_box.mp hx i)

/-- Every nonempty signed subsum supplies its required coefficient order. -/
def Precise (d : ι → ℕ) (L : ι → ℝ) (C : ℝ) (z : ι → α → ZMod q) (x : ι → α) : Prop :=
  ∀ J : Finset ι, J.Nonempty → budget d L J ≤ C * (addOrderOf (partialSum z J x) : ℝ)

/-- The degree- and conductor-weighted lengths on the right of Theorem 7.2. -/
structure Lengths (d H : ι → ℕ) (m : ι → ℕ) (L : ι → ℝ) : Prop where
  lower : ∀ i, 1 ≤ L i
  upper : ∀ i, L i ≤ sides H i
  subset : ∀ J : Finset ι, J.Nonempty → budget d L J ≤ joint m J

omit [DecidableEq ι] in
theorem label_count [Fintype β] [DecidableEq β] (u : ι → Finset α) (l : ι → α → β) :
    (∏ i, (labels u l i).card) ≤ Fintype.card β ^ Fintype.card ι := by
  have h := prod_le_prod (s := univ) (fun i _ => card_le_univ (labels u l i))
  simpa using h

namespace RationalData

variable (D : RationalData q d)

omit [NeZero q] in
theorem good_of_precise (c : ι → ZMod q) (t : ZMod q) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) (ht : total (D.phase c) x = t)
    (hp : Precise d L C (D.phase c) x) :
    Leading.Good d (D.cleared c t) L C x := by
  refine ⟨D.vanishes _ _ _ hu ht, fun J hJ => ?_⟩
  rw [atSite, D.order_top c t J x hu ht]
  exact hp J hJ

omit [NeZero q] in
theorem fibre_bound (h : Leading.Tiled d C ε K) (hq : 1 < q)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hs : ∀ i, s i ⊆ interval (a i) (H i))
    (c : ι → ZMod q) (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod q)))
    (hp : ∀ x ∈ box s, Precise d L C (D.phase c) x) (t : ZMod q) :
    ((fibre (box s) (total (D.phase c)) t).card : ℝ) ≤ K * volume H ^ ε * ∏ i, sides H i / L i := by
  refine h.bound q hq (D.cleared c t) a H L hl hh _ ((filter_subset _ _).trans (box_sites hs)) ?_
  intro x hx
  rcases mem_filter.mp hx with ⟨hx, ht⟩
  exact D.good_of_precise c t x (fun i => hu i _ (mem_box.mp hx i)) ht (hp x hx)

theorem moment_on_pieces [DecidableEq β] (h : Leading.Tiled d C ε K) (hq : 1 < q)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hs : ∀ i, s i ⊆ interval (a i) (H i))
    (c : ι → ZMod q) (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod q)))
    (l : ι → ℤ → β) (hp : ∀ b ∈ box (labels s l), ∃ σ : ι → Bool,
      ∀ x ∈ box (piece s l b), Precise d L C (orient σ (D.phase c)) x)
    (w : ι → ℤ → ℂ) :
    mixed s (D.phase c) w ≤ ((box (labels s l)).card : ℝ) *
      (K * volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  refine mixed_signed_pieces s _ w l fun b hb => ?_
  obtain ⟨σ, hσ⟩ := hp b hb
  refine ⟨σ, ?_⟩
  rw [← phase_signed] at hσ ⊢
  exact D.fibre_bound h hq hl hh (fun i => (piece_subset s l b i).trans (hs i))
    _ (fun i x hx => hu i x (piece_subset s l b i hx)) hσ

theorem moment_of_finite_labels [Fintype β] [DecidableEq β] (h : Leading.Tiled d C ε K)
    (hq : 1 < q) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    (hs : ∀ i, s i ⊆ interval (a i) (H i)) (c : ι → ZMod q)
    (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod q)))
    (l : ι → ℤ → β) (hp : ∀ b ∈ box (labels s l), ∃ σ : ι → Bool,
      ∀ x ∈ box (piece s l b), Precise d L C (orient σ (D.phase c)) x)
    (w : ι → ℤ → ℂ) :
    mixed s (D.phase c) w ≤
      ((Fintype.card β : ℝ) ^ Fintype.card ι * K) * volume H ^ ε *
        (∏ i, sides H i / L i) * weightMass s w := by
  have hcard : ((box (labels s l)).card : ℝ) ≤ (Fintype.card β : ℝ) ^ Fintype.card ι := by
    rw [card_box]
    exact_mod_cast label_count s l
  have hpay : 0 ≤ K * volume H ^ ε * ∏ i, sides H i / L i :=
    mul_nonneg (mul_nonneg h.nonneg (Real.rpow_nonneg (volume_nonneg _) _))
      (prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hl i)))
  refine (D.moment_on_pieces h hq hl hh hs c hu l hp w).trans ?_
  rw [mul_assoc ((Fintype.card β : ℝ) ^ Fintype.card ι) K, mul_assoc ((Fintype.card β : ℝ) ^ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hpay) (weightMass_nonneg _ _)

end RationalData

/-- The actual support sizes give a matching obstruction for indicator weights. -/
theorem indicator_scale (s : ι → Finset ℤ) (c : ι → ZMod q)
    (hs : ∀ i, ∀ x ∈ s i, IsUnit (x : ZMod q)) (hne : ∀ i, (s i).Nonempty) :
    scale (fun i => ((s i).card : ℝ)) (fun i => addOrderOf (c i)) * weightMass s (fun _ _ => 1) ≤
      mixed s (fun i => reciprocal (c i)) (fun _ _ => 1) := by
  obtain ⟨J, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset ι))
    (fun J => vol (fun i => ((s i).card : ℝ)) J / joint (fun i => addOrderOf (c i)) J)
  unfold scale worst
  rw [hj, div_mul_eq_mul_div, div_le_iff₀ (joint_pos (fun _ => addOrderOf_pos _) J), mul_comm _ (joint _ _)]
  exact reciprocal_lower s c hs hne J

end BoxMoments
