module

public import BoxMoments.Patches.Real
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Clearing rational parameters uniformly

The rational root theorem applied after subtracting each integral value
gives one common multiplier, the absolute leading coefficient. Scaling
the roots costs at most its D-th power in the common denominator.
-/

@[expose] public section

noncomputable section

open Polynomial IsFractionRing

namespace BoxMoments.Patch

variable {P : ℤ[X]} {a D M : ℕ} {x : ℚ} {z : ℤ}

theorem root_integer (hd : 0 < P.natDegree) (hx : (liftQ P).eval x = (z : ℚ)) :
    ∃ n : ℤ, (P.leadingCoeff.natAbs : ℚ)*x = n := by
  have hz : aeval x (P - C z) = 0 := by
    rw [aeval_def, eval₂_sub, eval₂_C, sub_eq_zero]
    rw [liftQ, eval_map] at hx
    exact hx
  have hden := den_dvd_of_is_root hz
  rw [leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C_of_ne_zero hd.ne', sub_zero,
    coeff_natDegree] at hden
  obtain ⟨t,ht⟩ := Int.dvd_natAbs.mpr hden
  have hn : ((den ℤ x : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp (den ℤ x).prop)
  have he : (↑(num ℤ x) : ℚ) / (↑(den ℤ x : ℤ) : ℚ) = x := mk'_num_den' ℤ x
  have he' := (div_eq_iff hn).mp he
  refine ⟨num ℤ x * t, ?_⟩
  rw [← Int.cast_natCast, ht, Int.cast_mul, Int.cast_mul, he']
  ring

def scaled (P : ℤ[X]) (a D : ℕ) := C ((a : ℤ)^(D - P.natDegree)) * P.scaleRoots a

theorem scaled_degree (P : ℤ[X]) (a D : ℕ) : (scaled P a D).natDegree ≤ P.natDegree :=
  (natDegree_C_mul_le _ _).trans_eq (natDegree_scaleRoots _ _)

theorem scaled_eval (h : P.natDegree ≤ D) (a : ℕ) (x : ℚ) :
    (liftQ (scaled P a D)).eval ((a : ℚ)*x) = (a : ℚ)^D * (liftQ P).eval x := by
  rw [liftQ, liftQ, scaled, eval_map, eval_map, eval₂_mul, eval₂_C]
  have he := scaleRoots_eval₂_mul (p := P) (Int.castRingHom ℚ) x (a : ℤ)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at he
  rw [he, ← mul_assoc, map_pow]
  simp only [Int.coe_castRingHom, Int.cast_natCast, ← pow_add, Nat.sub_add_cancel h]

theorem scaled_integer_value (hd : P.natDegree ≤ D)
    (hx : (liftQ P).eval x = (M : ℚ) * (z : ℚ)) {y : ℤ} (hy : (a : ℚ)*x = y) :
    (scaled P a D).eval y = (↑(M*a^D) : ℤ)*z := by
  apply Int.cast_injective (α := ℚ)
  rw [← lift_eval, ← hy, scaled_eval hd, hx]
  push_cast
  ring

end BoxMoments.Patch
