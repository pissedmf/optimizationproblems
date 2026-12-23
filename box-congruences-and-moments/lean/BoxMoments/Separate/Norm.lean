module

public import BoxMoments.Divisors.Normalize
public import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# The p-adic absolute value on the integer coefficients

We keep the patch polynomials over the integers and use real radii
for their Gauss norms. No ramified field extension is needed.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing.Local

variable {p : ℕ} [Fact p.Prime]

def norm (p : ℕ) [Fact p.Prime] : AbsoluteValue ℤ ℝ where
  toFun z := (padicNorm p z : ℝ)
  map_mul' x y := by rw [Int.cast_mul,padicNorm.mul,Rat.cast_mul]
  nonneg' z := Rat.cast_nonneg.mpr (padicNorm.nonneg _)
  eq_zero' z := by
    rw [Rat.cast_eq_zero]
    exact ⟨fun h => Int.cast_eq_zero.mp (padicNorm.zero_of_padicNorm_eq_zero h),
      fun h => by rw [h,Int.cast_zero,padicNorm.zero]⟩
  add_le' x y := by
    rw [Int.cast_add,← Rat.cast_add,Rat.cast_le]
    exact padicNorm.triangle_ineq _ _

theorem ultrametric (p : ℕ) [Fact p.Prime] : IsNonarchimedean (norm p) := by
  intro x y
  change (padicNorm p ((x+y : ℤ) : ℚ) : ℝ) ≤ max (padicNorm p x : ℝ) (padicNorm p y)
  rw [Int.cast_add,← Rat.cast_max,Rat.cast_le]
  exact padicNorm.nonarchimedean

theorem bound {z : ℤ} {a : ℕ} (h : (p:ℤ)^a ∣ z) :
    norm p z ≤ (p:ℝ)^(-(a:ℝ)) := by
  change (padicNorm p z : ℝ) ≤ _
  have hh := padicNorm.dvd_iff_norm_le.mp (by rw [Int.natCast_pow]; exact h :
    ((p^a:ℕ):ℤ) ∣ z)
  have hc := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_zpow,Rat.cast_natCast,← Real.rpow_intCast,Int.cast_neg,Int.cast_natCast] at hc
  exact hc

theorem exact_norm {z : ℤ} {a : ℕ} (h : Exact p a z) :
    norm p z = (p:ℝ)^(-(a:ℝ)) := by
  change (padicNorm p z : ℝ) = _
  rw [Divisors.norm_of_exact h,Divisors.norm_power,padicNorm.padicNorm_p_of_prime,
    Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,Real.rpow_neg (by positivity),
    Real.rpow_natCast,inv_pow]

end BoxMoments.Separate
