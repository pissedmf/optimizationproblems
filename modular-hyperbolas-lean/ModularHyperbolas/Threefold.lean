module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-!
# The hyperplane example in §13

We work at a generic tuple over a ground field, using algebraic independence of
the first three coordinates as the definition of genericity on the hyperplane.
An affine change of parameter saves two generators in each plane projection.
The divisor calculation at the end takes the geometric input as hypotheses.
-/

@[expose] public section

namespace ModularHyperbolas.Threefold

open Polynomial

variable {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K]
variable {ι : Type} [Fintype ι]

/-- A family of algebraically independent values in a finitely generated algebra
has size at most the number of generators. -/
theorem card_le_of_mem_adjoin {σ : Type} [Fintype σ] {x : ι → K}
    (hx : AlgebraicIndependent k x) (g : σ → K)
    (hg : ∀ i, x i ∈ Algebra.adjoin k (Set.range g)) :
    Fintype.card ι ≤ Fintype.card σ := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hg
  choose p hp using hg
  have h : AlgebraicIndependent k p := by
    apply AlgebraicIndependent.of_comp (MvPolynomial.aeval g : MvPolynomial σ k →ₐ[k] K)
    rwa [show (MvPolynomial.aeval g : MvPolynomial σ k →ₐ[k] K) ∘ p = x from funext hp]
  have hcard := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Cardinal.mk_fintype] at hcard
  exact_mod_cast hcard

private theorem eval_mem (B : Subalgebra k K) {t : K} (ht : t ∈ B) (f : K[X])
    (hc : ∀ j : Fin (f.natDegree + 1), f.coeff j ∈ B) : f.eval t ∈ B := by
  rw [eval_eq_sum_range]
  exact B.sum_mem fun i hi =>
    B.mul_mem (hc ⟨i, Finset.mem_range.mp hi⟩) (B.pow_mem ht i)

/-- Once two of the parameters are fixed at zero and one, only the remaining
parameters and the two lists of coefficients are needed to evaluate the map. -/
private theorem normalized_pair {f g : K[X]} {t : ι → K} {i j : ι}
    (hi : t i = 0) (hj : t j = 1)
    (h : AlgebraicIndependent k (Sum.elim (fun a => f.eval (t a)) (fun a => g.eval (t a)))) :
    Fintype.card ι ≤ f.natDegree + g.natDegree := by
  classical
  have hne : j ≠ i := fun he => zero_ne_one (hi.symm.trans ((congrArg t he.symm).trans hj))
  let rem := (Finset.univ.erase i).erase j
  have hm : Fintype.card ↥rem = Fintype.card ι - 1 - 1 := by
    unfold rem
    rw [Fintype.card_coe, Finset.card_erase_of_mem (by simp [hne]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let u : Fin (f.natDegree + 1) ⊕ Fin (g.natDegree + 1) ⊕ ↥rem → K :=
    Sum.elim (fun a => f.coeff a) (Sum.elim (fun b => g.coeff b) (fun c => t c))
  let B := Algebra.adjoin k (Set.range u)
  have hu (a) : u a ∈ B := Algebra.subset_adjoin (Set.mem_range_self a)
  have ht (a) : t a ∈ B := by
    by_cases ha : a = i
    · rw [ha, hi]
      exact B.zero_mem
    by_cases hb : a = j
    · rw [hb, hj]
      exact B.one_mem
    exact hu (.inr (.inr ⟨a, by simp [rem, ha, hb]⟩))
  have bound := card_le_of_mem_adjoin h u (by
    rintro (a | a)
    · exact eval_mem B (ht a) f fun b => hu (.inl b)
    · exact eval_mem B (ht a) g fun b => hu (.inr (.inl b)))
  simp only [Fintype.card_sum, Fintype.card_fin, hm] at bound
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨j, i, hne⟩
  omega

/-- If a polynomial map to the plane hits an independently general tuple of at
least two points, the sum of its coordinate degrees is at least the tuple size. -/
theorem plane_degree_bound {f g : K[X]} {t : ι → K}
    (hc : 1 < Fintype.card ι)
    (h : AlgebraicIndependent k (Sum.elim (fun a => f.eval (t a)) (fun a => g.eval (t a)))) :
    Fintype.card ι ≤ f.natDegree + g.natDegree := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hc
  have hji : t j ≠ t i := by
    intro he
    have hd : (Sum.inl j : ι ⊕ ι) = Sum.inl i := h.injective (congrArg (fun z => f.eval z) he)
    exact hij (Sum.inl.inj hd.symm)
  have hn : t j - t i ≠ 0 := sub_ne_zero.mpr hji
  let L : K[X] := C (t j - t i) * X + C (t i)
  let s (a : ι) := (t a - t i) / (t j - t i)
  have hLs (a : ι) : L.eval (s a) = t a := by
    simp only [L, s, eval_add, eval_mul, eval_C, eval_X]
    rw [mul_div_cancel₀ _ hn, sub_add_cancel]
  have hd : L.natDegree ≤ 1 := by
    unfold L
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  have hd' (p : K[X]) : (p.comp L).natDegree ≤ p.natDegree := by
    rw [natDegree_comp]
    simpa using Nat.mul_le_mul_left p.natDegree hd
  refine le_trans ?_ (Nat.add_le_add (hd' f) (hd' g))
  apply normalized_pair (k := k) (t := s) (i := i) (j := j)
  · simp [s]
  · exact div_self hn
  · simp only [eval_comp, hLs]
    exact h

omit [Fintype ι] in
/-- Projecting a generic tuple on `x+y+z+w = 0` to the last two coordinates
gives a generic tuple in the plane. The substitution has a left inverse,
obtained by setting `x = -(z+w)` and `y = 0`. -/
theorem second_projection {x y z w : ι → K}
    (h : AlgebraicIndependent k (Sum.elim (Sum.elim x y) z))
    (he : ∀ i, x i + y i + z i + w i = 0) :
    AlgebraicIndependent k (Sum.elim z w) := by
  let X₃ : (ι ⊕ ι) ⊕ ι → MvPolynomial ((ι ⊕ ι) ⊕ ι) k := MvPolynomial.X
  let X₂ : ι ⊕ ι → MvPolynomial (ι ⊕ ι) k := MvPolynomial.X
  let u : ι ⊕ ι → MvPolynomial ((ι ⊕ ι) ⊕ ι) k :=
    Sum.elim (fun i => X₃ (.inr i))
      (fun i => -(X₃ (.inl (.inl i)) + X₃ (.inl (.inr i)) + X₃ (.inr i)))
  let v : (ι ⊕ ι) ⊕ ι → MvPolynomial (ι ⊕ ι) k :=
    Sum.elim (Sum.elim (fun i => -(X₂ (.inl i) + X₂ (.inr i))) (fun _ => 0))
      (fun i => X₂ (.inl i))
  have hinv : (MvPolynomial.aeval v).comp (MvPolynomial.aeval u) =
      AlgHom.id k (MvPolynomial (ι ⊕ ι) k) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i) <;> simp [u, v, X₂, X₃]
  have hu : AlgebraicIndependent k u := by
    apply Function.LeftInverse.injective (g := MvPolynomial.aeval v)
    intro p
    exact DFunLike.congr_fun hinv p
  let φ : MvPolynomial ((ι ⊕ ι) ⊕ ι) k →ₐ[k] K := MvPolynomial.aeval (Sum.elim (Sum.elim x y) z)
  have hp : φ ∘ u = Sum.elim z w := by
    funext a
    rcases a with i | i
    · simp [φ, u, X₃]
    · simpa [φ, u, X₃] using (neg_eq_of_add_eq_zero_right (he i))
  rw [← hp]
  exact hu.map' (f := φ) h

/-- A polynomial curve on the affine hyperplane of §13. -/
structure Curve (K : Type*) [Field K] where
  x : K[X]
  y : K[X]
  z : K[X]
  w : K[X]
  relation : x + y + z + w = 0

namespace Curve

/-- Sum of coordinate degrees. A constant or zero coordinate contributes zero. -/
noncomputable def degree (P : Curve K) : ℕ :=
  P.x.natDegree + P.y.natDegree + P.z.natDegree + P.w.natDegree

/-- The first three coordinates identify the hyperplane with affine three-space. -/
def Generic (k : Type) [Field k] [Algebra k K] (P : Curve K) {J : Type} (t : J → K) : Prop :=
  AlgebraicIndependent k (Sum.elim (Sum.elim (fun i => P.x.eval (t i))
    (fun i => P.y.eval (t i))) (fun i => P.z.eval (t i)))

/-- A nonconstant curve has at least two nonconstant coordinates. -/
theorem two_le_degree (P : Curve K) (hne : 0 < P.degree) : 2 ≤ P.degree := by
  have h (a b c d : K[X]) (hr : a + b + c + d = 0) :
      d.natDegree ≤ max (max a.natDegree b.natDegree) c.natDegree := by
    rw [← neg_eq_of_add_eq_zero_right hr, natDegree_neg]
    exact (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) le_rfl)
  have hw := h _ _ _ _ P.relation
  have hx := h P.y P.z P.w P.x (by rw [← P.relation]; ac_rfl)
  have hy := h P.x P.z P.w P.y (by rw [← P.relation]; ac_rfl)
  have hz := h P.x P.y P.w P.z (by rw [← P.relation]; ac_rfl)
  unfold degree at hne ⊢
  omega

/-- The interpolation obstruction, with `E` the total coordinate degree and
`A` the size of a generic tuple. No height inequality is used. -/
theorem degree_bound {P : Curve K} {t : ι → K} (hne : 0 < P.degree)
    (h : Generic k P t) : 2 * Fintype.card ι ≤ P.degree := by
  by_cases hc : 1 < Fintype.card ι
  · unfold Generic at h
    have h₁ := plane_degree_bound (f := P.x) (g := P.y) (t := t) hc
      (h.comp Sum.inl Sum.inl_injective)
    have h₂ := plane_degree_bound (f := P.z) (g := P.w) (t := t) hc
      (second_projection h (by
        intro i
        simpa only [eval_add, eval_zero] using congrArg (eval (t i)) P.relation))
    unfold degree
    omega
  · have := two_le_degree P hne
    omega

/-- The direction `(1,-1,0,0)` through the point `(a,b,c,-(a+b+c))`. -/
noncomputable def line (a b c : K) : Curve K where
  x := X + C a
  y := -X + C b
  z := C c
  w := -C (a + b + c)
  relation := by simp only [map_add]; abel

@[simp]
theorem degree_line (a b c : K) : (line a b c).degree = 2 := by
  simp only [degree, line, natDegree_add_C, natDegree_neg, natDegree_X, natDegree_C]

end Curve

/-- All ratios realized at a generic tuple over an extension of `k`. -/
def ratios (k : Type) [Field k] : Set ℝ :=
  {r | ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (A : ℕ) (P : Curve K) (t : Fin A → K),
    0 < A ∧ 0 < P.degree ∧ P.Generic k t ∧ r = (A : ℝ) / (P.degree : ℝ)}

/-- The line through the generic point over the rational function field realizes
equality with `A = 1` and `E = 2`. -/
theorem half_mem_ratios (k : Type) [Field k] : 1 / 2 ∈ ratios k := by
  let I := (Fin 1 ⊕ Fin 1) ⊕ Fin 1
  let R := MvPolynomial I k
  let F := FractionRing R
  let φ := IsScalarTower.toAlgHom k R F
  let u : I → F := φ ∘ MvPolynomial.X
  have hu : AlgebraicIndependent k u :=
    (IsTranscendenceBasis.mvPolynomial I k).1.map' (f := φ) (IsFractionRing.injective R F)
  let P := Curve.line (u (.inl (.inl 0))) (u (.inl (.inr 0))) (u (.inr 0))
  refine ⟨F, inferInstance, inferInstance, 1, P, fun _ => 0, by decide, by simp [P], ?_, by simp [P]⟩
  unfold Curve.Generic
  have h : Sum.elim (Sum.elim (fun _ : Fin 1 => P.x.eval 0) (fun _ : Fin 1 => P.y.eval 0))
      (fun _ : Fin 1 => P.z.eval 0) = u := by
    funext i
    rcases i with (i | i) | i <;> simp [P, Curve.line, Fin.eq_zero i]
  rw [h]
  exact hu

/-- In §13 the supremum of `A/E` is attained and is exactly one half. -/
theorem greatest_ratio (k : Type) [Field k] : IsGreatest (ratios k) (1 / 2) := by
  refine ⟨half_mem_ratios k, ?_⟩
  rintro _ ⟨K, _, _, A, P, t, _, hp, hg, rfl⟩
  have hd := Curve.degree_bound hp hg
  rw [Fintype.card_fin] at hd
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num), one_mul, mul_comm]
  exact_mod_cast hd

/-- The interpolation supremum as a real number. -/
theorem supremum_ratio (k : Type) [Field k] : sSup (ratios k) = 1 / 2 :=
  (greatest_ratio k).csSup_eq

/-! ### Local substitutions in the two base ideals at a crossing -/

section Crossing

open Ideal

variable {R : Type*} [CommRing R]

/-- On the `w`-chart, the substitutions `u = w u'`, `v = w v'`
make both base ideals principal. -/
theorem w_chart (w u' v' : R) :
    Ideal.span {w, w * u'} = Ideal.span {w} ∧
    Ideal.span {w, w * v'} = Ideal.span {w} :=
  ⟨span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _),
    span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right _ _)⟩

/-- On the `u`-chart, only the second pencil has a residual base ideal.
Exchanging the two pencils gives the `v`-chart. -/
theorem u_chart (u w' v' : R) :
    Ideal.span {u * w', u} = Ideal.span {u} ∧
    Ideal.span {u * w', u * v'} = Ideal.span {u} * Ideal.span {w', v'} := by
  refine ⟨span_pair_eq_span_right_iff_dvd.mpr (dvd_mul_right _ _), ?_⟩
  rw [Ideal.span_insert, Ideal.span_insert w', Ideal.mul_sup,
    span_singleton_mul_span_singleton, span_singleton_mul_span_singleton]

end Crossing

/-! ### Numerical divisor comparison

Here `B` stands for the pullback of the hyperplane at infinity, `P,Q` for
the sums of the two types of exceptional divisors, `L` for the logarithmic
canonical class and `H` for the weighted pole class. These classes, the cone
of pseudo-effective classes and intersection with `B²` are supplied as data.
This part does not construct a compactification or its intersection theory.
-/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Adding the four pencil classes counts each point exceptional twice and
each line exceptional once. The point set can be any finite incidence list
in which exactly two pencils meet at every point. -/
theorem sum_pencils {J : Type*} [Fintype J] (B : V) (P : J → V) (Q : Fin 4 → V)
    (atPoint : J → Finset (Fin 4)) (h : ∀ j, (atPoint j).card = 2) :
    (∑ i, (B - (∑ j with i ∈ atPoint j, P j) - Q i)) =
      (4 : ℝ) • B - (2 : ℝ) • (∑ j, P j) - ∑ i, Q i := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have hp : (∑ i, ∑ j with i ∈ atPoint j, P j) = (2 : ℝ) • (∑ j, P j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_mem _ _ (fun _ => P j), Finset.univ_inter, Finset.sum_const, h,
      ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [hp, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

/-- Numerical data of the blowups used in §13, including the two class formulas. -/
structure DivisorData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  cone : ConvexCone ℝ V
  B : V
  P : V
  Q : V
  L : V
  H : V
  test : V →ₗ[ℝ] ℝ
  nonneg : ∀ v ∈ cone, 0 ≤ test v
  testB : test B = 1
  testP : test P = 0
  testQ : test Q = 0
  memP : P ∈ cone
  memQ : Q ∈ cone
  logClass : L = (-3 : ℝ) • B + (2 : ℝ) • P + Q
  poleClass : H = (4 : ℝ) • B - (2 : ℝ) • P - Q

namespace DivisorData

variable (D : DivisorData V)

/-- No positive multiple of the log class lies in the cone. -/
theorem log_multiple_not_mem {a : ℝ} (ha : 0 < a) : a • D.L ∉ D.cone := by
  intro h
  have hn := D.nonneg _ h
  rw [D.logClass] at hn
  simp only [map_smul, map_add, smul_eq_mul, D.testB, D.testP, D.testQ] at hn
  linarith

/-- Parameters where the twisted log class belongs to the cone. -/
def admissible : Set ℝ := {t | 0 ≤ t ∧ D.L + t • D.H ∈ D.cone}

/-- At `3/4` the class is a positive combination of `P` and `Q`. Below it,
the intersection functional is strictly negative. -/
theorem least_admissible : IsLeast D.admissible (3 / 4) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · have h : D.L + (3 / 4 : ℝ) • D.H = (1 / 2 : ℝ) • D.P + (1 / 4 : ℝ) • D.Q := by
      rw [D.logClass, D.poleClass]
      module
    rw [h]
    exact D.cone.add_mem (D.cone.smul_mem (by norm_num) D.memP)
      (D.cone.smul_mem (by norm_num) D.memQ)
  · rintro t ⟨_, ht⟩
    have hn := D.nonneg _ ht
    rw [D.logClass, D.poleClass] at hn
    simp only [map_add, map_sub, map_smul, smul_eq_mul, D.testB, D.testP, D.testQ] at hn
    linarith

/-- The pseudo-effective threshold computed from the numerical data. -/
theorem threshold : sInf D.admissible = 3 / 4 :=
  D.least_admissible.csInf_eq

/-- The numerical input in §13 leaves a gap of exactly one quarter. -/
theorem interpolation_gap (k : Type) [Field k] :
    sInf D.admissible - sSup (ratios k) = 1 / 4 := by
  rw [D.threshold, supremum_ratio]
  norm_num

/-- For any error strictly less than a quarter, no generic interpolation
ratio reaches the numerical threshold minus the error. -/
theorem obstruction {η r : ℝ} (hη : η < 1 / 4) (hr : r ∈ ratios k) :
    r < sInf D.admissible - η := by
  rw [D.threshold]
  have h := (greatest_ratio k).2 hr
  linarith

end DivisorData

end ModularHyperbolas.Threefold
