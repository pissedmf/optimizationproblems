module

public import BoxMoments.Surface.Sharpness
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The pole of a coefficient can contribute the whole correction

For a single linear factor the normalized difference is a monomial
of order a+b, even though the variable itself has pole budget b.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Surface

theorem corrected_ratio {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (z : K) (a b : ℕ) :
    (z*t^b+(t^a)⁻¹)/(t^a)⁻¹-1 = z*t^(a+b) := by
  rw [div_inv_eq_mul,add_mul,inv_mul_cancel₀ (pow_ne_zero a ht),add_sub_cancel_right,pow_add]
  ring

theorem correction {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (a b : ℕ) :
    rootMultiplicity 0 (C z * X^(a+b)) = a + (C z * X^b).natDegree := by
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hz),natDegree_X_pow,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hz) (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_C,zero_add]
  simpa using rootMultiplicity_X_sub_C_pow (0:K) (a+b)

end BoxMoments.Surface
