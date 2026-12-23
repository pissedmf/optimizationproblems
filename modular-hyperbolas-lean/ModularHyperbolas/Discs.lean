module

public import ModularHyperbolas.Local
public import ModularHyperbolas.GaussContact
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The root count on normalized discs in Lemma 9.1

The discs are given by affine charts with nonzero scale and disjoint images
of the closed unit ball. This file proves the root bound, including repeated
roots, and the polynomial nonvanishing argument after reduction. It does not
construct maximal integral discs.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace ModularHyperbolas.Discs

variable {K J σ : Type*} [Field K] [Fintype σ] [Fintype J]

/-- Substitution costs at most the weighted sum of the coordinate degrees. -/
theorem comp_degree (T : MvPolynomial σ K) (u : σ → K[X]) (d : σ → ℕ)
    (hdeg : ∀ i, T.degreeOf i ≤ d i) :
    (MvPolynomial.eval₂Hom C u T).natDegree ≤ ∑ i, d i * (u i).natDegree := by
  change (MvPolynomial.eval₂ C u T).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, d i * (u i).natDegree := sum_le_sum fun i _ =>
      natDegree_pow_le.trans (Nat.mul_le_mul_right _
        (MvPolynomial.degreeOf_le_iff.mp (hdeg i) m hm))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

omit [Field K] in
/-- A root belongs to at most one disc, occurrence by occurrence. -/
private theorem count_disjoint (s : Multiset K) (p : J → K → Prop) [∀ j, DecidablePred (p j)]
    (hd : ∀ i j x, p i x → p j x → i = j) :
    ∑ j, (s.filter (p j)).card ≤ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.filter_cons, Multiset.card_add, Multiset.card_cons, sum_add_distrib]
    rw [add_comm s.card]
    refine Nat.add_le_add ?_ ih
    by_cases hex : ∃ i, p i x
    · obtain ⟨i, hi⟩ := hex
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [hi]
      · intro j _ hji
        have hj : ¬p j x := fun h => hji (hd j i x h hi)
        simp [hj]
    · push Not at hex
      simp [hex]

omit [Fintype σ] in
/-- Choose the scale for the finitely many nonzero positive-degree Taylor
coefficients. All scaled coefficients are integral, one is a unit, and every
larger radius violates at least one coefficient bound. -/
theorem exists_scale [IsAlgClosed K] (v : AbsoluteValue K ℝ) (s : Finset σ)
    (hs : s.Nonempty) (c : σ → K) (n : σ → ℕ)
    (hc : ∀ i ∈ s, c i ≠ 0) (hn : ∀ i ∈ s, 0 < n i) :
    ∃ a : K, a ≠ 0 ∧ (∀ i ∈ s, v (c i * a ^ n i) ≤ 1) ∧
      (∃ i ∈ s, v (c i * a ^ n i) = 1) ∧
      ∀ b : K, v a < v b → ∃ i ∈ s, 1 < v (c i * b ^ n i) := by
  classical
  have h (i : σ) : ∃ a : K, i ∈ s → c i * a ^ n i = 1 := by
    by_cases hi : i ∈ s
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c i)⁻¹ (hn i hi)
      exact ⟨a, fun _ => by rw [ha, mul_inv_cancel₀ (hc i hi)]⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose a ha using h
  obtain ⟨j, hj, hjmin⟩ := s.exists_min_image (fun i => v (a i)) hs
  have aj : a j ≠ 0 := by
    intro heq
    have h₁ := ha j hj
    simp [heq, zero_pow (hn j hj).ne'] at h₁
  refine ⟨a j, aj, ?_, ⟨j, hj, by rw [ha j hj, map_one]⟩, ?_⟩
  · intro i hi
    calc
      _ ≤ v (c i * a i ^ n i) := by
        rw [map_mul, map_mul, map_pow, map_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (v.nonneg _) (hjmin i hi) _) (v.nonneg _)
      _ = 1 := by rw [ha i hi, map_one]
  · intro b hb
    refine ⟨j, hj, ?_⟩
    calc
      1 = v (c j * a j ^ n j) := by rw [ha j hj, map_one]
      _ < _ := by
        rw [map_mul, map_mul, map_pow, map_pow]
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hb (v.nonneg _) (hn j hj).ne') (v.pos (hc j hj))

/-- For the centered polynomials `w i = u i (mark + X)`, there is a single
maximal coefficient-integral scale. At least one positive-degree coefficient
has absolute value one. -/
theorem centered_scale [IsAlgClosed K] (v : AbsoluteValue K ℝ) (w : σ → K[X])
    (h0 : ∀ i, v ((w i).coeff 0) ≤ 1)
    (hw : ∃ i n, 0 < n ∧ (w i).coeff n ≠ 0) :
    ∃ a : K, a ≠ 0 ∧
      (∀ i n, v (((w i).comp (C a * X)).coeff n) ≤ 1) ∧
      (∃ i n, 0 < n ∧ v (((w i).comp (C a * X)).coeff n) = 1) ∧
      ∀ b : K, v a < v b → ∃ i n, 1 < v (((w i).comp (C b * X)).coeff n) := by
  classical
  let s : Finset (Σ _ : σ, ℕ) := univ.sigma fun i => (w i).support.erase 0
  have mem (i : σ) (n : ℕ) : (⟨i,n⟩ : Σ _ : σ, ℕ) ∈ s ↔
      0 < n ∧ (w i).coeff n ≠ 0 := by
    simp [s, mem_erase, Nat.pos_iff_ne_zero]
  have hs : s.Nonempty := by
    obtain ⟨i, n, hn⟩ := hw
    exact ⟨⟨i,n⟩, (mem i n).mpr hn⟩
  obtain ⟨a, ha, hint, ⟨⟨i,n⟩, hin, heq⟩, hbig⟩ :=
    exists_scale v s hs (fun p => (w p.1).coeff p.2) (fun p => p.2)
      (fun p hp => ((mem _ _).mp hp).2) (fun p hp => ((mem _ _).mp hp).1)
  simp only [comp_C_mul_X_coeff]
  refine ⟨a, ha, ?_, ⟨i, n, ((mem i n).mp hin).1, heq⟩, ?_⟩
  · intro j k
    by_cases hk : k = 0
    · simpa [hk] using h0 j
    by_cases hc : (w j).coeff k = 0
    · simp [hc]
    exact hint ⟨j, k⟩ ((mem j k).mpr ⟨Nat.pos_of_ne_zero hk, hc⟩)
  · intro b hb
    obtain ⟨⟨j, k⟩, _, h⟩ := hbig b hb
    exact ⟨j, k, h⟩

/-- Charts with pairwise disjoint images of the unit ball. -/
def DisjointCharts (v : AbsoluteValue K ℝ) (a b : J → K) : Prop :=
  ∀ i j x y, v x ≤ 1 → v y ≤ 1 → a i * x + b i = a j * y + b j → i = j

/-- The image of the unit ball under the chart `x ↦ a * x + b`. -/
def disc (v : AbsoluteValue K ℝ) (a b : K) : Set K := {x | v (x - b) ≤ v a}

omit [Fintype J] in
/-- Maximal distinct closed discs are disjoint. Here maximality means that
containment among the selected discs forces equality of their labels. -/
theorem disjoint_of_maximal {v : AbsoluteValue K ℝ} (hna : IsNonarchimedean v)
    (a b : J → K) (hmax : ∀ i j, disc v (a i) (b i) ⊆ disc v (a j) (b j) → i = j) :
    DisjointCharts v a b := by
  have member (i : J) (x : K) (hx : v x ≤ 1) : v ((a i * x + b i) - b i) ≤ v (a i) := by
    rw [add_sub_cancel_right, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) hx
  have nested (i j : J) (t : K) (hi : v (t - b i) ≤ v (a i))
      (hj : v (t - b j) ≤ v (a j)) (hij : v (a i) ≤ v (a j)) : i = j := by
    have hb : v (b i - b j) ≤ v (a j) := by
      have h := hna (b i - t) (t - b j)
      rw [sub_add_sub_cancel, v.map_sub (b i) t] at h
      exact h.trans (max_le (hi.trans hij) hj)
    apply hmax
    intro z hz
    have h := hna (z - b i) (b i - b j)
    rw [sub_add_sub_cancel] at h
    exact h.trans (max_le (le_trans hz hij) hb)
  intro i j x y hx hy hxy
  have hi := member i x hx
  rw [hxy] at hi
  rcases le_total (v (a i)) (v (a j)) with h | h
  · exact nested i j _ hi (member j y hy) h
  · exact (nested j i _ (member j y hy) hi h).symm

/-- Affine reparametrization preserves the multiplicities of roots. -/
theorem affine_root_count (v : AbsoluteValue K ℝ) (G : K[X]) (a b : J → K)
    (ha : ∀ j, a j ≠ 0) (hd : DisjointCharts v a b) :
    ∑ j, (((G.comp (C (a j) * X + C (b j))).roots).filter (fun x => v x ≤ 1)).card ≤
      G.natDegree := by
  simp_rw [roots_comp_C_mul_X_add_C G (a _) (b _) (isUnit_iff_ne_zero.mpr (ha _)),
    Multiset.filter_map, Multiset.card_map]
  refine le_trans (count_disjoint _ _ ?_) (card_roots' _)
  intro i j x hi hj
  apply hd i j _ _ hi hj
  simp [ha]

/-- The budget `E` for `Contact.contact_matrix` after substitution and passage
to the normalized affine charts of Section 9.1. -/
theorem root_budget (v : AbsoluteValue K ℝ) (T : MvPolynomial σ K)
    (u : σ → K[X]) (d : σ → ℕ) (hdeg : ∀ i, T.degreeOf i ≤ d i)
    (a b : J → K) (ha : ∀ j, a j ≠ 0) (hd : DisjointCharts v a b) :
    let G := MvPolynomial.eval₂Hom C u T
    let P := fun j => G.comp (C (a j) * X + C (b j))
    ∑ j, ((P j).roots.filter (fun x => v x ≤ 1)).card ≤ ∑ i, d i * (u i).natDegree :=
  (affine_root_count v _ a b ha hd).trans (comp_degree T u d hdeg)

variable {k : Type*} [Field k] {n : ℕ}

/-- A nonconstant reduced map meeting a site with the no-curve property
cannot be contained in the reduced hypersurface. The parameter at the
site can be arbitrary. -/
theorem reduced_ne_zero (f : MvPolynomial (Fin n) k) (x : Fin n → k)
    (hsite : NoPolynomialCurve f x) (u : Fin n → (AlgebraicClosure k)[X])
    (t : AlgebraicClosure k) (ht : ∀ i, eval t (u i) = algebraMap k _ (x i))
    (hu : ∃ i, 0 < (u i).natDegree) :
    MvPolynomial.eval₂Hom (C.comp (algebraMap k (AlgebraicClosure k))) u f ≠ 0 := by
  intro heq
  let φ := C.comp (algebraMap k (AlgebraicClosure k))
  let w (i : Fin n) := (u i).comp (X + C t)
  have h0 (i : Fin n) : eval 0 (w i) = algebraMap k _ (x i) := by
    simpa [w, eval_comp] using ht i
  have hcomp : MvPolynomial.eval₂Hom φ w =
      (compRingHom (X + C t)).comp (MvPolynomial.eval₂Hom φ u) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, compRingHom]
    · intro i
      simp [w, compRingHom]
      rfl
  have hw : MvPolynomial.eval₂Hom φ w f = 0 := by
    rw [hcomp, RingHom.comp_apply]
    change compRingHom (X + C t) (MvPolynomial.eval₂Hom (C.comp (algebraMap k _)) u f) = 0
    rw [heq, map_zero]
  obtain ⟨i, hi⟩ := hu
  obtain ⟨a, ha⟩ := hsite w h0 hw i
  have hdeg : (w i).natDegree = (u i).natDegree := by
    simp [w, natDegree_comp]
  rw [ha, natDegree_C] at hdeg
  exact hi.ne hdeg

/-- Integral coefficients and a nonzero reduction imply unit Gauss norm.
The coefficient test is the only residue-ring input. -/
theorem norm_of_reduction (v : AbsoluteValue K ℝ) (p : K[X])
    {L : Type*} [Field L] (q : L[X])
    (hint : ∀ i, v (p.coeff i) ≤ 1)
    (hred : ∀ i, v (p.coeff i) < 1 → q.coeff i = 0)
    (hq : q ≠ 0) : gaussNorm v 1 p = 1 := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm v 1 p
    simpa [hi] using hint i
  · by_contra! h
    apply hq
    ext i
    rw [coeff_zero]
    apply hred
    simpa using (le_gaussNorm v p zero_le_one i).trans_lt h

variable {A : Type*} [CommRing A]

/-- Coefficient specialization commutes with substituting a polynomial map. -/
private theorem map_substitution (ρ : A →+* K) (T : MvPolynomial (Fin n) A)
    (U : Fin n → A[X]) :
    (MvPolynomial.eval₂Hom C U T).map ρ =
      MvPolynomial.eval₂Hom C (fun i => (U i).map ρ) (MvPolynomial.map ρ T) := by
  have h : (Polynomial.mapRingHom ρ).comp (MvPolynomial.eval₂Hom C U) =
      (MvPolynomial.eval₂Hom C (fun i => (U i).map ρ)).comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h T

/-- The Gauss norm of the normalized substitution is one. Here `A` supplies
integral coefficients, `ι` includes them into the valued field, and `ρ` reduces
them. The reduced equation is defined over `k`, but the reduced curve is
allowed to have coefficients in the algebraic closure. -/
theorem normalized_norm (v : AbsoluteValue K ℝ) (ι : A →+* K)
    (ρ : A →+* AlgebraicClosure k) (hint : ∀ a, v (ι a) ≤ 1)
    (hred : ∀ a, v (ι a) < 1 → ρ a = 0)
    (T : MvPolynomial (Fin n) A) (f : MvPolynomial (Fin n) k)
    (hf : MvPolynomial.map ρ T = MvPolynomial.map (algebraMap k _) f)
    (x : Fin n → k) (hsite : NoPolynomialCurve f x) (U : Fin n → A[X])
    (t : AlgebraicClosure k) (ht : ∀ i, eval t ((U i).map ρ) = algebraMap k _ (x i))
    (hu : ∃ i, 0 < ((U i).map ρ).natDegree) :
    gaussNorm v 1 (MvPolynomial.eval₂Hom C (fun i => (U i).map ι) (MvPolynomial.map ι T)) = 1 := by
  rw [← map_substitution]
  let p := MvPolynomial.eval₂Hom C U T
  refine norm_of_reduction v _ (p.map ρ) ?_ ?_ ?_
  · intro i
    rw [coeff_map]
    exact hint _
  · intro i hi
    rw [coeff_map] at hi ⊢
    exact hred _ hi
  · have eq : (MvPolynomial.eval₂Hom C (fun i => (U i).map ρ)).comp
        (MvPolynomial.map (algebraMap k (AlgebraicClosure k))) =
        MvPolynomial.eval₂Hom (C.comp (algebraMap k (AlgebraicClosure k)))
          (fun i => (U i).map ρ) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro i
        simp
    unfold p
    rw [map_substitution, hf, ← RingHom.comp_apply, eq]
    exact reduced_ne_zero f x hsite _ t ht hu

private theorem comp_substitution (T : MvPolynomial (Fin n) K) (u : Fin n → K[X]) (q : K[X]) :
    (MvPolynomial.eval₂Hom C u T).comp q =
      MvPolynomial.eval₂Hom C (fun i => (u i).comp q) T := by
  have h : (compRingHom q).comp (MvPolynomial.eval₂Hom C u) =
      MvPolynomial.eval₂Hom C (fun i => (u i).comp q) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [compRingHom]
    · intro i
      simp
  exact DFunLike.congr_fun h T

/-- Lemma 9.1 after choosing disjoint normalized charts. The integral models
`U j` specialize to the given coordinate curve on the chart indexed by `j`.
Every reduction is nonconstant and meets a marked site. The two conclusions
supply the root budget and normalization in `Contact.contact_matrix`. -/
theorem disc_inputs (v : AbsoluteValue K ℝ) (ι : A →+* K)
    (ρ : A →+* AlgebraicClosure k) (hint : ∀ a, v (ι a) ≤ 1)
    (hred : ∀ a, v (ι a) < 1 → ρ a = 0)
    (T : MvPolynomial (Fin n) A) (f : MvPolynomial (Fin n) k)
    (hf : MvPolynomial.map ρ T = MvPolynomial.map (algebraMap k _) f)
    (d : Fin n → ℕ) (hdeg : ∀ i, (MvPolynomial.map ι T).degreeOf i ≤ d i)
    (u : Fin n → K[X]) (a b : J → K) (ha : ∀ j, a j ≠ 0) (hd : DisjointCharts v a b)
    (U : J → Fin n → A[X])
    (hU : ∀ j i, (U j i).map ι = (u i).comp (C (a j) * X + C (b j)))
    (x : J → Fin n → k) (hsite : ∀ j, NoPolynomialCurve f (x j))
    (t : J → AlgebraicClosure k)
    (ht : ∀ j i, eval (t j) ((U j i).map ρ) = algebraMap k _ (x j i))
    (hu : ∀ j, ∃ i, 0 < ((U j i).map ρ).natDegree) :
    let G := MvPolynomial.eval₂Hom C u (MvPolynomial.map ι T)
    let P := fun j => G.comp (C (a j) * X + C (b j))
    (∑ j, ((P j).roots.filter (fun x => v x ≤ 1)).card ≤ ∑ i, d i * (u i).natDegree) ∧
      ∀ j, gaussNorm v 1 (P j) = 1 := by
  refine ⟨root_budget v _ u d hdeg a b ha hd, fun j => ?_⟩
  change gaussNorm v 1 ((MvPolynomial.eval₂Hom C u _).comp _) = 1
  rw [comp_substitution]
  simp_rw [← hU]
  exact normalized_norm v ι ρ hint hred T f hf (x j) (hsite j) (U j) (t j) (ht j) (hu j)

end ModularHyperbolas.Discs
