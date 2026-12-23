module

public import ModularHyperbolas.Contact
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# From split polynomials to the contact matrix

The absolute value is multiplicative, with additive depth `-log |x - y|`.
A depth cap `m` avoids infinite real values even when a mark is a root.
The first threshold lies in `[0,m]`, so capping does not alter the conclusion.
`Factorization` records the linear factors in every normalized disc. Repeated
roots have separate indices. Roots outside the unit ball are unrestricted in
number and drop out after normalization. The main theorem `contact_matrix`
constructs the factorization from algebraic closedness.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Real

namespace ModularHyperbolas.Contact

variable {K J R I : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- A point in a labelled normalized closed disc. -/
structure Point (J : Type*) (v : AbsoluteValue K ℝ) where
  disc : J
  coord : K
  integral : v coord ≤ 1

variable [DecidableEq J] {m : ℝ} (hna : IsNonarchimedean v)

private theorem exp_neg_min (a b : ℝ) :
    exp (-min a b) = max (exp (-a)) (exp (-b)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (exp_le_exp.mpr (neg_le_neg h))]
  · rw [min_eq_right h, max_eq_right (exp_le_exp.mpr (neg_le_neg h))]

omit [DecidableEq J] in
include hna in
private theorem distance_le_one (x y : Point J v) : v (x.coord - y.coord) ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (hna _ _).trans
  rw [v.map_neg]
  exact max_le x.integral y.integral

/-- Capped distance. Distinct discs have no common depth. -/
def distCap (m : ℝ) (x y : Point J v) : ℝ :=
  if x.disc = y.disc then max (exp (-m)) (v (x.coord - y.coord)) else 1

private theorem distCap_pos (x y : Point J v) : 0 < distCap m x y := by
  unfold distCap
  split
  · exact lt_max_of_lt_left (exp_pos _)
  · exact zero_lt_one

include hna in
private theorem distCap_le_one (hm : 0 < m) (x y : Point J v) : distCap m x y ≤ 1 := by
  unfold distCap
  split
  · exact max_le (exp_le_one_iff.mpr (neg_nonpos.mpr hm.le)) (distance_le_one hna x y)
  · exact le_rfl

include hna in
private theorem distCap_trans (hm : 0 < m) (x y z : Point J v) :
    distCap m x z ≤ max (distCap m x y) (distCap m y z) := by
  by_cases hxy : x.disc = y.disc
  · by_cases hyz : y.disc = z.disc
    · simp only [distCap, hxy, hyz, ↓reduceIte]
      have h := hna (x.coord - y.coord) (y.coord - z.coord)
      rw [sub_add_sub_cancel] at h
      exact max_le (le_max_of_le_left (le_max_left _ _))
        (h.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
    · have h : distCap m y z = 1 := ite_eq_right hyz
      rw [h]
      exact le_max_of_le_right (distCap_le_one hna hm _ _)
  · have h : distCap m x y = 1 := ite_eq_right hxy
    rw [h]
    exact le_max_of_le_left (distCap_le_one hna hm _ _)

/-- The normalized disc depth, truncated at the target height. -/
def discDepth (hm : 0 < m) : Depth (Point J v) where
  val x y := -log (distCap m x y)
  nonneg x y := by
    have h := log_le_log (distCap_pos x y) (distCap_le_one hna hm x y)
    rw [log_one] at h
    exact neg_nonneg.mpr h
  symm x y := by simp only [distCap, eq_comm (a := x.disc), v.map_sub x.coord y.coord]
  trans x y z := by
    apply neg_le_neg_iff.mp
    apply exp_le_exp.mp
    rw [exp_neg_min, neg_neg, neg_neg, neg_neg, exp_log (distCap_pos _ _),
      exp_log (distCap_pos _ _), exp_log (distCap_pos _ _)]
    exact distCap_trans hna hm _ _ _

theorem discDepth_self (hm : 0 < m) (x : Point J v) :
    (discDepth hna hm).val x x = m := by
  simp [discDepth, distCap, max_eq_left (exp_pos _).le]

/-- The cap disappears in a stopped contact. The zero-distance branch
implements the convention that a zero difference has infinite valuation. -/
theorem discDepth_min (hm : 0 < m) (x y : Point J v) {t : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) :
    min t ((discDepth hna hm).val x y) =
      if x.disc = y.disc then
        if v (x.coord - y.coord) = 0 then t else min t (-log (v (x.coord - y.coord)))
      else 0 := by
  by_cases hd : x.disc = y.disc
  · rw [ite_eq_left hd]
    apply neg_injective
    apply Real.exp_injective
    rw [exp_neg_min]
    change max _ (exp (- -log (distCap m x y))) = _
    rw [neg_neg, exp_log (distCap_pos _ _), distCap, ite_eq_left hd, ← max_assoc,
      max_eq_left (exp_le_exp.mpr (neg_le_neg htm))]
    by_cases hz : v (x.coord - y.coord) = 0
    · rw [ite_eq_left hz, hz, max_eq_left (exp_pos _).le]
    · rw [ite_eq_right hz, exp_neg_min, neg_neg, exp_log ((v.nonneg _).lt_of_ne (Ne.symm hz))]
  · simp [discDepth, distCap, hd, min_eq_right ht]

/-- A split polynomial in each normalized disc. Only the inside roots `r`
enter the common budget. The data are indexed lists allowing multiplicity. -/
structure Factorization [Fintype R] (P : J → K[X]) (r : R → Point J v) where
  coeff : J → K
  count : J → ℕ
  outside : ∀ j, Fin (count j) → K
  outside_gt : ∀ j a, 1 < v (outside j a)
  split : ∀ j, P j = C (coeff j) * (∏ a, (X - C (outside j a))) *
    ∏ a : R, if (r a).disc = j then X - C (r a).coord else 1

include hna in
private theorem norm_shifted_linear (z a : K) {c : ℝ} (hc : 0 < c) :
    gaussNorm v c ((X - C a).comp (X + C z)) = max c (v (z - a)) := by
  rw [sub_comp, X_comp, C_comp, add_sub_assoc, ← map_sub]
  apply le_antisymm
  · have hX : gaussNorm v c (X : K[X]) = c := by
      rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]
    simpa only [hX, gaussNorm_C] using
      isNonarchimedean_gaussNorm v hna hc.le X (C (z - a))
  · apply max_le
    · have hb := le_gaussNorm v (X + C (z - a)) hc.le 1
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C] at hb
      simpa using hb
    · have hb := le_gaussNorm v (X + C (z - a)) hc.le 0
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C] at hb
      simpa using hb

omit [DecidableEq J] in
include hna in
private theorem outside_dist (z : Point J v) (a : K) (ha : 1 < v a) :
    v (z.coord - a) = v a := by
  have hlt := z.integral.trans_lt ha
  apply le_antisymm
  · rw [sub_eq_add_neg]
    apply (hna _ _).trans
    rw [v.map_neg]
    exact max_le hlt.le le_rfl
  · have h := hna (a - z.coord) z.coord
    rw [sub_add_cancel, v.map_sub] at h
    exact (le_max_iff.mp h).resolve_right (not_le.mpr hlt)

include hna in
private theorem norm_prod {A : Type*} [Fintype A] (p : A → K[X]) {c : ℝ} (hc : 0 < c) :
    gaussNorm v c (∏ a, p a) = ∏ a, gaussNorm v c (p a) := by
  let _ := gaussNorm_isAbsoluteValue hna hc
  exact IsAbsoluteValue.map_prod _ _ _

include hna in
private theorem inside_factor (z y : Point J v) (hm : 0 < m) {t : ℝ}
    (ht : 0 ≤ t) (htm : t ≤ m) :
    gaussNorm v (exp (-t))
        ((if y.disc = z.disc then X - C y.coord else 1).comp (X + C z.coord)) =
      exp (-min t ((discDepth hna hm).val z y)) := by
  rw [exp_neg_min]
  change _ = max _ (exp (- -log (distCap m z y)))
  rw [neg_neg, exp_log (distCap_pos _ _)]
  by_cases hy : y.disc = z.disc
  · rw [ite_eq_left hy, norm_shifted_linear hna _ _ (exp_pos _), distCap, ite_eq_left hy.symm,
      ← max_assoc, max_eq_left (exp_le_exp.mpr (neg_le_neg htm))]
  · rw [ite_eq_right hy, one_comp, distCap, ite_eq_right (Ne.symm hy),
      max_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr ht))]
    simpa using gaussNorm_C v (exp (-t)) (1 : K)

section Split

variable [Fintype R] {P : J → K[X]} {r : R → Point J v} (F : Factorization P r)

/-- Weighted Gauss norm before cancelling the factors from outside the disc. -/
private theorem raw_norm (hm : 0 < m) (z : Point J v) {t : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) :
    gaussNorm v (exp (-t)) ((P z.disc).comp (X + C z.coord)) =
      (v (F.coeff z.disc) * ∏ a, v (F.outside z.disc a)) *
        exp (-(∑ a, min t ((discDepth hna hm).val z (r a)))) := by
  have ht' := exp_pos (-t)
  rw [F.split, mul_comp, mul_comp, C_comp, Polynomial.prod_comp, Polynomial.prod_comp,
    gaussNorm_mul hna ht', gaussNorm_mul hna ht', gaussNorm_C, norm_prod hna _ ht',
    norm_prod hna _ ht', ← sum_neg_distrib, Real.exp_sum]
  congr 2
  · refine prod_congr rfl fun a _ => ?_
    rw [norm_shifted_linear hna _ _ ht', outside_dist hna z _ (F.outside_gt _ a)]
    exact max_eq_right ((exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans (F.outside_gt _ a).le)
  · exact funext fun a => inside_factor hna z (r a) hm ht htm

include F in
/-- Weighted Gauss norm after centering at the marked point. Normalization
at radius one cancels all factors coming from outside the disc. -/
theorem gauss_contact_formula (hm : 0 < m) (z : Point J v)
    (hnorm : gaussNorm v 1 (P z.disc) = 1) {t : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) :
    gaussNorm v (exp (-t)) ((P z.disc).comp (X + C z.coord)) =
      exp (-(∑ a, min t ((discDepth hna hm).val z (r a)))) := by
  let o : Point J v := ⟨z.disc, 0, by simp⟩
  have h := raw_norm hna F hm o (le_refl 0) hm.le
  have zero (a : R) : min 0 ((discDepth hna hm).val o (r a)) = 0 :=
    min_eq_left ((discDepth hna hm).nonneg _ _)
  simp only [zero, sum_const_zero, neg_zero, exp_zero, mul_one] at h
  have hn : v (F.coeff z.disc) * ∏ a, v (F.outside z.disc a) = 1 := by
    simpa [o, hnorm] using h.symm
  rw [raw_norm hna F hm z ht htm, hn, one_mul]

/-- For a polynomial normalized at radius one, a small constant term
controls its entire Gauss norm at the smaller radius. -/
private theorem norm_le_radius (p : K[X]) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : gaussNorm v 1 p = 1) (h₀ : v (p.coeff 0) ≤ c) : gaussNorm v c p ≤ c := by
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm v c p
  rw [hi]
  by_cases h : i = 0
  · simpa [h] using h₀
  have h₁ := le_gaussNorm v p zero_le_one i
  rw [hp, one_pow, mul_one] at h₁
  exact (mul_le_of_le_one_left (pow_nonneg hc.le _) h₁).trans (pow_le_of_le_one hc.le hc1 h)

include F in
theorem reaches_height (hm : 0 < m) (z : Point J v)
    (hnorm : gaussNorm v 1 (P z.disc) = 1)
    (heval : v ((P z.disc).eval z.coord) ≤ exp (-m)) :
    m ≤ ∑ a, (discDepth hna hm).val z (r a) := by
  let p := (P z.disc).comp (X + C z.coord)
  have hp : gaussNorm v 1 p = 1 := by
    have h := gauss_contact_formula hna F hm z hnorm (le_refl 0) hm.le
    simpa only [min_eq_left ((discDepth hna hm).nonneg _ _), sum_const_zero, neg_zero,
      exp_zero] using h
  have h₀ : v (p.coeff 0) ≤ exp (-m) := by
    simpa [p, coeff_zero_eq_eval_zero, eval_comp] using heval
  have h := norm_le_radius p (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr hm.le)) hp h₀
  unfold p at h
  rw [gauss_contact_formula hna F hm z hnorm hm.le le_rfl, exp_le_exp, neg_le_neg_iff] at h
  exact h.trans (sum_le_sum fun a _ => min_le_right _ _)

include F in
/-- Lemma 8.1 for split polynomials over a nonarchimedean absolute value.
An explicit factorization supplies the root list in place of an algebraic
closure assumption. The weights in the quadratic form range over all reals.
The norm inequalities say that each threshold is the *first* hitting time. -/
theorem gauss_contact [Fintype I] [Nonempty I] [DecidableEq I]
    (hm : 0 < m) (z : I → Point J v) {E : ℕ} (hE : Fintype.card R ≤ E)
    (hnorm : ∀ j, gaussNorm v 1 (P j) = 1)
    (heval : ∀ i, v ((P (z i).disc).eval (z i).coord) ≤ exp (-m)) :
    let D : Depth (Point J v) := discDepth hna hm
    ∃ β : I → ℝ,
      (∀ i, 0 < β i ∧ β i ≤ m) ∧
      (∀ i, gaussNorm v (exp (-β i)) ((P (z i).disc).comp (X + C (z i).coord)) = exp (-m)) ∧
      (∀ i, ∀ t, 0 ≤ t → t < β i →
        exp (-m) < gaussNorm v (exp (-t)) ((P (z i).disc).comp (X + C (z i).coord))) ∧
      (∀ i, (∑ a, min (β i) (D.val (z i) (r a))) = m) ∧
      (∀ i, matrix D z β i i = β i) ∧
      (∀ w : I → ℝ, m / E * (∑ i, w i) ^ 2 ≤
        ∑ i, ∑ j, w i * w j * matrix D z β i j) ∧
      ∃ i, m * Fintype.card I / E ≤
        β i + ∑ j ∈ univ.erase i, min (β i) (D.val (z i) (z j)) := by
  let D : Depth (Point J v) := discDepth hna hm
  obtain ⟨β, hb, hc, ht, hd, hp, hs⟩ :=
    contact D z r hm hE (fun i => reaches_height hna F hm (z i) (hnorm _) (heval i))
  have hbm (i : I) : β i ≤ m := by
    calc
      β i = matrix D z β i i := (hd i).symm
      _ ≤ D.val (z i) (z i) := min_le_right _ _
      _ = m := discDepth_self hna hm _
  refine ⟨β, fun i => ⟨hb i, hbm i⟩, ?_, ?_, hc, hd, hp, hs⟩
  · intro i
    rw [gauss_contact_formula hna F hm (z i) (hnorm _) (hb i).le (hbm i), hc i]
  · intro i t ht₀ htb
    rw [gauss_contact_formula hna F hm (z i) (hnorm _) ht₀ (htb.le.trans (hbm i)),
      exp_lt_exp, neg_lt_neg_iff]
    exact ht i t htb

end Split

/-- The quadratic form bound in the usual matrix notation. -/
theorem posSemidef_sub_const {Y : Type*} [Fintype I] (D : Depth Y) (z : I → Y)
    (β : I → ℝ) (c : ℝ)
    (hq : ∀ w : I → ℝ, c * (∑ i, w i) ^ 2 ≤
      ∑ i, ∑ j, w i * w j * matrix D z β i j) :
    (Matrix.of (matrix D z β) - Matrix.of (fun _ _ : I => c)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial, Matrix.sub_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply,
      Matrix.of_apply, Matrix.of_apply, matrix, matrix, min_comm (β i), D.symm (z i) (z j)]
  intro w
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply, mul_sum]
  have heq (i j : I) :
      w i * ((matrix D z β i j - c) * w j) =
        w i * w j * matrix D z β i j - c * (w i * w j) := by ring
  simp_rw [heq, sum_sub_distrib, ← mul_sum, ← sum_mul]
  simpa only [pow_two, sub_nonneg] using hq w

section AlgebraicallyClosed

variable [Fintype J] (P : J → K[X])

private theorem prod_get (s : Multiset K) :
    (∏ a, (X - C (s.toList.get a))) = (s.map fun x => X - C x).prod := by
  let f : K → K[X] := fun x => X - C x
  change (∏ a, (f ∘ s.toList.get) a) = _
  rw [← Fin.prod_ofFn, ← List.map_ofFn, List.ofFn_get, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList]

/-- Enumerate each occurrence of each root in the unit ball of its disc. -/
private def rootIndex (v : AbsoluteValue K ℝ) (P : J → K[X]) :=
  Σ j : J, Fin (((P j).roots.filter (fun x => v x ≤ 1)).toList.length)

private instance : Fintype (rootIndex v P) := by unfold rootIndex; infer_instance

private def rootPoint : rootIndex v P → Point J v
  | ⟨j, i⟩ =>
    ⟨j, ((P j).roots.filter (fun x => v x ≤ 1)).toList.get i,
      (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.get_mem _ i))).2⟩

private def splitRoots [IsAlgClosed K] : Factorization P (rootPoint (v := v) P) where
  coeff j := (P j).leadingCoeff
  count j := ((P j).roots.filter (fun x => ¬ v x ≤ 1)).toList.length
  outside j i := ((P j).roots.filter (fun x => ¬ v x ≤ 1)).toList.get i
  outside_gt j i :=
    lt_of_not_ge (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.get_mem _ i))).2
  split j := by
    let s (k : J) := (P k).roots.filter (fun x => v x ≤ 1)
    let t (k : J) := (P k).roots.filter (fun x => ¬ v x ≤ 1)
    have split : s j + t j = (P j).roots := Multiset.filter_add_not _ _
    have inside :
        (∏ a : rootIndex v P, if (rootPoint P a).disc = j then X - C (rootPoint P a).coord else 1) =
          ((s j).map fun x => X - C x).prod := by
      change (∏ a : (Σ k, Fin ((s k).toList.length)),
        if a.1 = j then X - C ((s a.1).toList.get a.2) else 1) = _
      rw [Fintype.prod_sigma, prod_eq_single_of_mem j (mem_univ _)]
      · simp only [↓reduceIte]
        exact prod_get _
      · intro k _ h
        simp [h]
    rw [inside, prod_get]
    conv_lhs => rw [(IsAlgClosed.splits (P j)).eq_prod_roots, ← split,
      Multiset.map_add, Multiset.prod_add]
    rw [mul_assoc, mul_comm ((s j).map _).prod]

/-- Lemma 8.1. The bound on the sum of multiset cardinalities counts roots
inside all normalized discs, with multiplicity. The absolute value is related
to the additive valuation by `|x| = exp (-v(x))`. Distinct labels separate
discs. The theorem even allows repeated marks. -/
theorem contact_matrix [IsAlgClosed K] [Fintype I] [Nonempty I] [DecidableEq I]
    (hm : 0 < m) (z : I → Point J v) {E : ℕ}
    (hE : ∑ j, ((P j).roots.filter (fun x => v x ≤ 1)).card ≤ E)
    (hnorm : ∀ j, gaussNorm v 1 (P j) = 1)
    (heval : ∀ i, v ((P (z i).disc).eval (z i).coord) ≤ exp (-m)) :
    let D : Depth (Point J v) := discDepth hna hm
    ∃ β : I → ℝ,
      (∀ i, 0 < β i ∧ β i ≤ m) ∧
      (∀ i, gaussNorm v (exp (-β i)) ((P (z i).disc).comp (X + C (z i).coord)) = exp (-m)) ∧
      (∀ i, ∀ t, 0 ≤ t → t < β i →
        exp (-m) < gaussNorm v (exp (-t)) ((P (z i).disc).comp (X + C (z i).coord))) ∧
      (∀ i, matrix D z β i i = β i) ∧
      (∀ w : I → ℝ, m / E * (∑ i, w i) ^ 2 ≤
        ∑ i, ∑ j, w i * w j * matrix D z β i j) ∧
      (Matrix.of (matrix D z β) - Matrix.of (fun _ _ : I => m / E)).PosSemidef ∧
      ∃ i, m * Fintype.card I / E ≤
        β i + ∑ j ∈ univ.erase i, min (β i) (D.val (z i) (z j)) := by
  have hcard : Fintype.card (rootIndex v P) ≤ E := by
    unfold rootIndex
    simpa only [Fintype.card_sigma, Fintype.card_fin, Multiset.length_toList] using hE
  obtain ⟨β, hb, hit, first, _, hd, hp, hs⟩ :=
    gauss_contact hna (splitRoots P) hm z hcard hnorm heval
  exact ⟨β, hb, hit, first, hd, hp, posSemidef_sub_const _ _ _ _ hp, hs⟩

end AlgebraicallyClosed

end ModularHyperbolas.Contact
