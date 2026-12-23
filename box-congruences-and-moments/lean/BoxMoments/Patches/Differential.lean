module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic

/-!
# Logarithmic derivatives of two powers

The modular cancellation works over every commutative ring. A single
unit coefficient makes a polynomial a non-zero-divisor by McCoy's theorem.
Constancy is proved separately in characteristic zero.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Patch

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

def bracket (b c : ℕ) (P Q : R[X]) :=
  C (b : R) * (derivative P * Q) - C (c : R) * (derivative Q * P)

theorem bracket_map (b c : ℕ) (P Q : R[X]) (f : R →+* S) :
    (bracket b c P Q).map f = bracket b c (P.map f) (Q.map f) := by
  simp only [bracket, Polynomial.map_sub, Polynomial.map_mul, derivative_map,
    C_eq_natCast, Polynomial.map_natCast]

theorem derivative_times_self (P : R[X]) (b : ℕ) :
    derivative (P ^ b) * P = C (b : R) * derivative P * P ^ b := by
  cases b with
  | zero => simp
  | succ b =>
    rw [derivative_pow_succ, Nat.cast_succ, pow_succ]
    ring

/-- Differentiate a coefficientwise congruence and cancel the power.
The scalar need not be invertible. -/
theorem bracket_of_relation {P Q : R[X]} {b c : ℕ} {u : R}
    (h : P ^ b = C u * Q ^ c) (hP : IsUnit (P.coeff 0)) :
    bracket b c P Q = 0 := by
  have hd := congrArg derivative h
  rw [derivative_mul, derivative_C, zero_mul, zero_add] at hd
  have hreg := (nonZeroDivisors R[X]).pow_mem
    (mem_nonZeroDivisors_of_coeff_mem 0 hP.mem_nonZeroDivisors) b
  apply mem_nonZeroDivisors_iff_right.mp hreg
  calc
    _ = derivative (P ^ b) * P * Q - C (c : R) * (derivative Q * P) * P ^ b := by
          rw [derivative_times_self, bracket]
          ring
    _ = 0 := by
      rw [hd, h]
      linear_combination C u * P * derivative_times_self Q c

theorem wronskian_powers {P Q : R[X]} {b c : ℕ}
    (h : bracket b c P Q = 0) (hP : P ∈ nonZeroDivisors R[X])
    (hQ : Q ∈ nonZeroDivisors R[X]) : wronskian (P ^ b) (Q ^ c) = 0 := by
  apply mem_nonZeroDivisors_iff_right.mp ((nonZeroDivisors R[X]).mul_mem hP hQ)
  calc
    _ = (derivative (Q^c) * Q) * P * P^b - (derivative (P^b) * P) * Q * Q^c := by
      rw [wronskian]
      ring
    _ = -(bracket b c P Q) * P^b * Q^c := by
      rw [derivative_times_self, derivative_times_self, bracket]
      ring
    _ = 0 := by rw [h, neg_zero, zero_mul, zero_mul]

end Ring

theorem proportional {F : Type*} [Field F] [CharZero F] {P Q : F[X]}
    (hQ : Q ≠ 0) (hw : wronskian P Q = 0) (x y : F) :
    P.eval x * Q.eval y = P.eval y * Q.eval x := by
  classical
  let g := gcd P Q
  let A := P / g
  let B := Q / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hQ
  have hA : g * A = P := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hB : g * B = Q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hc : IsCoprime A B := isCoprime_div_gcd_div_gcd hQ
  have hz : wronskian A B = 0 := by
    apply (mul_eq_zero.mp (show g^2 * wronskian A B = 0 from ?_)).resolve_left (pow_ne_zero _ hg)
    rw [← hw, ← hA, ← hB, wronskian, wronskian, derivative_mul, derivative_mul]
    ring
  obtain ⟨da, db⟩ := hc.wronskian_eq_zero_iff.mp hz
  rw [← hA, ← hB, eq_C_of_derivative_eq_zero da, eq_C_of_derivative_eq_zero db]
  simp only [eval_mul, eval_C]
  ring

end BoxMoments.Patch
