module

public import Mathlib.FieldTheory.RatFunc.Luroth
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Recovering a polynomial from a rational function

A nonconstant polynomial in a rational function can only be polynomial
when the input has no finite pole. The reciprocal version uses a root
of the denominator and reverses the translated equation.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Curves

variable {K : Type*} [Field K]

abbrev inc (K : Type*) [Field K] := algebraMap K[X] (RatFunc K)

theorem poly_of_equation {x : RatFunc K} {P : K[X][X]}
    (h : aeval x P = 0) (hp : IsUnit P.leadingCoeff) :
    ∃ p, inc K p = x := by
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul P x h)
  obtain ⟨w,hw⟩ := hp.exists_left_inv
  refine ⟨w*q,?_⟩
  rw [Algebra.smul_def] at hq
  unfold inc
  rw [_root_.map_mul,hq,← mul_assoc,← _root_.map_mul,hw,_root_.map_one,one_mul]

theorem poly_of_aeval {p f : K[X]} (hp : 0 < p.natDegree) {x : RatFunc K}
    (h : aeval x p = inc K f) : ∃ q, inc K q = x := by
  let P := p.map (algebraMap K K[X])
  have hl : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by simpa [P] using hp)
  refine poly_of_equation (P := P - C f) ?_ ?_
  · unfold P
    rw [aeval_sub,aeval_C,aeval_map_algebraMap,h,sub_self]
  · rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt hl)]
    unfold P
    rw [leadingCoeff_map_of_injective (algebraMap K K[X]).injective]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))).map _

theorem inv_poly_of_value {P : K[X][X]} {x : RatFunc K} (hx : x ≠ 0)
    (h : aeval x P = 0) (h0 : IsUnit (P.eval 0)) : ∃ q, inc K q = x⁻¹ := by
  let := invertibleOfNonzero hx
  have hc : IsUnit (P.coeff 0) := (coeff_zero_eq_eval_zero P).symm ▸ h0
  refine poly_of_equation (P := P.reverse) ?_ ?_
  · rw [aeval_def,← invOf_eq_inv,eval₂_reverse_eq_zero_iff]
    exact h
  · rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc.ne_zero]

theorem pole_at_root {x : RatFunc K} {p q f : K[X]} {a : K}
    (hx : x ≠ RatFunc.C a) (ha : q.eval a = 0) (hb : p.eval a ≠ 0)
    (he : aeval x p = inc K f * aeval x q) :
    ∃ w, inc K w = (x - RatFunc.C a)⁻¹ := by
  let P := p.map (algebraMap K K[X]) - C f * q.map (algebraMap K K[X])
  refine inv_poly_of_value (P := P.comp (X + C (C a))) (sub_ne_zero.mpr hx) ?_ ?_
  · rw [aeval_comp,aeval_add,aeval_X,aeval_C,RatFunc.algebraMap_C,sub_add_cancel]
    unfold P
    rw [aeval_sub,aeval_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap,he,sub_self]
  · rw [eval_comp,eval_add,eval_X,zero_add,eval_C]
    unfold P
    rw [eval_sub,eval_mul,eval_map,eval_map,algebraMap_eq,eval₂_at_apply,eval₂_at_apply,ha,
      _root_.map_zero,mul_zero,sub_zero]
    exact (isUnit_iff_ne_zero.mpr hb).map _

end BoxMoments.Curves
