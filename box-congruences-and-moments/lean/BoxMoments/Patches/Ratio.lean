module

public import BoxMoments.Patches.Small
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Rational values on an integral patch

Every pair on the patch with nonzero denominator gives the same quotient
in the rationals. No bound on the number of pairs follows.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Patch

def ratio (b c : ℕ) (z : ℤ × ℤ) : ℚ := (z.1 : ℚ)^b / (z.2 : ℚ)^c

def param (P Q : ℤ[X]) (x : ℤ) := (P.eval x, Q.eval x)

variable {P Q : ℤ[X]} {D U V N b c : ℕ}

theorem same_ratio (hp0 : P.coeff 0 ≠ 0) (h : bracket b c P Q = 0)
    {x y : ℤ} (hx : Q.eval x ≠ 0) (hy : Q.eval y ≠ 0) :
    ratio b c (param P Q x) = ratio b c (param P Q y) := by
  have hp : P ≠ 0 := by intro h0; simp [h0] at hp0
  have hq : Q ≠ 0 := by intro h0; simp [h0] at hx
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  have hp' := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hq' := (Polynomial.map_ne_zero_iff hf).mpr hq
  have hz : bracket b c (P.map f) (Q.map f) = 0 := by
    rw [← bracket_map, h, Polynomial.map_zero]
  have hw := wronskian_powers hz (mem_nonZeroDivisors_of_ne_zero hp')
    (mem_nonZeroDivisors_of_ne_zero hq')
  have he := proportional (pow_ne_zero _ hq') hw (f x) (f y)
  simp only [eval_pow, eval_map_apply] at he
  unfold ratio param
  exact (div_eq_div_iff (pow_ne_zero _ (Int.cast_ne_zero.mpr hx))
    (pow_ne_zero _ (Int.cast_ne_zero.mpr hy))).mpr he

theorem constant_on_patch (hn : 1 < N) {u : ZMod N} (hP : Small P D U) (hQ : Small Q D V)
    (hM : factor b c D * U * V < N)
    (h : reduce N P ^ b = C u * reduce N Q ^ c)
    (h0 : IsUnit ((P.coeff 0 : ℤ) : ZMod N))
    {x y : ℤ} (hx : Q.eval x ≠ 0) (hy : Q.eval y ≠ 0) :
    ratio b c (param P Q x) = ratio b c (param P Q y) :=
  by
    let : Fact (1 < N) := ⟨hn⟩
    have hp0 : P.coeff 0 ≠ 0 := by
      intro hp
      rw [hp, Int.cast_zero] at h0
      exact h0.ne_zero rfl
    exact same_ratio hp0 (bracket_vanishes hP hQ hM h h0) hx hy

end BoxMoments.Patch
