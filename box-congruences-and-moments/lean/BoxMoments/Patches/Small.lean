module

public import BoxMoments.Patches.Differential

/-!
# Lifting small logarithmic derivatives

With integral coefficient bounds U and V and degree at most D, the cost
of lifting the congruence is at most (b+c)(2D+1)DUV. It is independent
of the sizes of the coefficients of the powers themselves.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Patch

structure Small (P : ℤ[X]) (D U : ℕ) : Prop where
  degree : P.natDegree ≤ D
  coeff : ∀ i, (P.coeff i).natAbs ≤ U

variable {P Q : ℤ[X]} {D U V N b c : ℕ}

theorem Small.deriv (h : Small P D U) : Small (derivative P) D (D*U) := by
  refine ⟨(natDegree_derivative_le _).trans (by have := h.degree; omega), ?_⟩
  intro i
  rw [coeff_derivative, ← Nat.cast_succ, Int.natAbs_mul, Int.natAbs_natCast]
  rcases le_or_gt (i+1) D with hi | hi
  · rw [mul_comm]
    exact Nat.mul_le_mul hi (h.coeff _)
  · simp [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hi)]

theorem Small.product (hP : Small P D U) (hQ : Small Q D V) :
    Small (P * Q) (D+D) ((D+D+1) * (U*V)) := by
  have hdeg : (P*Q).natDegree ≤ D+D := natDegree_mul_le.trans (Nat.add_le_add hP.degree hQ.degree)
  refine ⟨hdeg, fun i => ?_⟩
  rcases le_or_gt i (D+D) with hi | hi
  · rw [coeff_mul]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have ht (z : ℕ × ℕ) (_ : z ∈ antidiagonal i) :
        (P.coeff z.1 * Q.coeff z.2).natAbs ≤ U * V := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hP.coeff _) (hQ.coeff _)
    exact (sum_le_card_nsmul _ _ _ ht).trans (by
      rw [Finset.Nat.card_antidiagonal, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hi))
  · simp [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi)]

def factor (b c D : ℕ) := (b+c) * (D+D+1) * D

theorem bracket_bound (hP : Small P D U) (hQ : Small Q D V) (b c i : ℕ) :
    ((bracket b c P Q).coeff i).natAbs ≤ factor b c D * U * V := by
  unfold bracket
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ ((hP.deriv.product hQ).coeff i))
    (Nat.mul_le_mul_left _ ((hQ.deriv.product hP).coeff i))).trans_eq ?_
  unfold factor
  ring

/-- Reduction of integral coefficients modulo N. -/
def reduce (N : ℕ) (P : ℤ[X]) := P.map (Int.castRingHom (ZMod N))

theorem exact_of_small {M : ℕ} (h : ∀ i, (P.coeff i).natAbs ≤ M)
    (hM : M < N) (hz : reduce N P = 0) : P = 0 := by
  ext i
  have hi := congrArg (fun f : (ZMod N)[X] => f.coeff i) hz
  simp only [reduce, coeff_map, Int.coe_castRingHom, coeff_zero] at hi
  rw [coeff_zero]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi) (by
      rw [Int.natAbs_natCast]
      exact (h i).trans_lt hM)

theorem bracket_vanishes {u : ZMod N} (hP : Small P D U) (hQ : Small Q D V)
    (hM : factor b c D * U * V < N)
    (h : reduce N P ^ b = C u * reduce N Q ^ c)
    (h0 : IsUnit ((P.coeff 0 : ℤ) : ZMod N)) : bracket b c P Q = 0 := by
  apply exact_of_small (bracket_bound hP hQ b c) hM
  rw [reduce, bracket_map]
  exact bracket_of_relation h (by rw [coeff_map]; exact h0)

end BoxMoments.Patch
