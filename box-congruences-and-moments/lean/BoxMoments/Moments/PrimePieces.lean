module

public import BoxMoments.Counting.Reduced
public import BoxMoments.Analysis.Translations

/-!
# Prime-field moments on nonzero pieces

Above the fixed approximation cutoff the signed subsums are all nonzero,
so the path estimate counts the fibres. For small primes the full box is
bounded in terms of the number of lists.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.RationalData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p K : ℕ} [Fact p.Prime] {r d H : ι → ℕ} {a : ι → ℤ} {s : ι → Finset ℤ}
  {L : ι → ℝ} {ε A : ℝ}

omit [DecidableEq ι] [Nonempty ι] in
theorem pay_ge_one (he : 0 ≤ ε) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) :
    1 ≤ volume H ^ ε * ∏ i, sides H i / L i :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (vol_one_le (fun i => (hl i).trans (hh i)) univ) he)
    (one_le_prod₀ fun i _ => (one_le_div (zero_lt_one.trans_le (hl i))).mpr (hh i))

omit [Nonempty ι] in
theorem tiny (hp : p ≤ Orientation.limit ι) (hs : ∀ i, s i ⊆ interval (a i) (H i))
    (hh : ∀ i, H i ≤ p) (z : ι → ℤ → ZMod p) (w : ι → ℤ → ℂ) :
    mixed s z w ≤ Orientation.loss ι * weightMass s w := by
  apply mixed_of_fibres
  intro t
  have hbox := prod_le_prod (s := univ) (fun i _ =>
    (card_le_card (hs i)).trans ((card_interval _ _).le.trans ((hh i).trans hp)))
  rw [prod_const, card_univ, ← card_box] at hbox
  unfold Orientation.loss
  exact_mod_cast ((card_filter_le _ _).trans hbox :
    (fibre (box s) (total z) t).card ≤ _)

theorem orient_nonzero (hp : Orientation.limit ι < p)
    (s : ι → Finset ℤ) (z : ι → ℤ → ZMod p) (hz : ∀ i, ∀ x ∈ s i, IsUnit (z i x)) :
    ∃ l : ι → ℤ → Orientation.Record ι, ∀ v ∈ box (labels s l), ∃ σ : ι → Bool,
      ∀ x ∈ box (piece s l v), Reduced (orient σ z) x := by
  have hp' : p.Prime := Fact.out
  obtain ⟨l, hl⟩ := Orientation.prime_power hp' (pow_one p).symm s z (fun _ => p)
    (fun _ => dvd_refl _) (fun i x hx => conductor_unit (hz i x hx))
  refine ⟨l, fun v hv => ?_⟩
  obtain ⟨σ, hσ⟩ := hl v hv
  refine ⟨σ, fun x hx J hJ he => ?_⟩
  obtain ⟨i, hi⟩ := hJ
  have hh := hσ x hx J i hi
  rw [ite_eq_left hp, one_mul, he, addOrderOf_zero] at hh
  exact hp'.one_lt.not_ge hh

def primeCost (ι : Type*) [Fintype ι] [DecidableEq ι] (A : ℝ) :=
  max (Orientation.loss ι) (Orientation.pieceCost ι * A)

theorem nonzero_moment (D : RationalData p r) (hdr : ∀ i, r i ≤ d i)
    (h : Path.Tiled (Grid.rect d) K ε A) (he : 0 ≤ ε)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hf : budget d L univ ≤ p)
    (hs : ∀ i, s i ⊆ interval (a i) (H i)) (hH : ∀ i, H i ≤ p)
    (hu : ∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod p)))
    (hv : ∀ i, ∀ x ∈ s i, IsUnit ((D.P i).eval (x : ZMod p))) (w : ι → ℤ → ℂ) :
    mixed s (D.phase (fun _ => 1)) w ≤
      primeCost ι A * (volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  have h1 := pay_ge_one he hl hh
  have hw := weightMass_nonneg s w
  rcases le_or_gt p (Orientation.limit ι) with hp | hp
  · refine (tiny hp hs hH _ w).trans (mul_le_mul_of_nonneg_right ?_ hw)
    exact (le_mul_of_one_le_right (zero_le_one.trans Orientation.loss_ge_one) h1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans h1))
  · obtain ⟨l, hl'⟩ := orient_nonzero hp s (D.phase (fun _ => 1))
      (fun i x hx => (isUnit_one.mul (hv i x hx)).mul (unit_inverse (hu i x hx)))
    have hc : ((box (labels s l)).card : ℝ) ≤ Orientation.pieceCost ι := by
      rw [card_box, Orientation.pieceCost]
      exact_mod_cast label_count s l
    refine (D.reduced_moment hdr h hl hh hf hs _ hu l hl' w).trans ?_
    apply mul_le_mul_of_nonneg_right _ hw
    rw [mul_assoc A, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hc h.nonneg).trans (le_max_right _ _)) (zero_le_one.trans h1)

end BoxMoments.RationalData
