module

public import BoxMoments.Widths.Signs

/-!
# The cost of choosing a reading and discarding failing subsets
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {η : ℝ}

theorem few_divisors (he : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q U : ℕ, 0 < q → 0 < U → q.Prime ∨ q ≤ U^2 →
      (q.divisors.card : ℝ) ≤ C * (U : ℝ)^η := by
  obtain ⟨C,hC,hc⟩ := Pairing.divisor_subpower (half_pos he)
  refine ⟨max 2 C,hC.trans (le_max_right _ _),?_⟩
  intro q U hq hu hs
  have hu' : 1 ≤ (U:ℝ) := Nat.one_le_cast.mpr hu
  rcases hs with hp|hs
  · have ht : (q.divisors.card:ℝ) = 2 := by simp [hp.divisors,Ne.symm hp.ne_one]
    rw [ht]
    exact (le_max_left 2 C).trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow hu' he.le))
  · refine (hc q hq).trans (mul_le_mul (le_max_right _ _) ?_
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
    calc
      _ ≤ ((U:ℝ)^2)^(η/2) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hs)
        (half_pos he).le
      _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),Nat.cast_ofNat,
                    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem count_subpower (n : ℕ) (he : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q U : ℕ, 0 < q → 0 < U → q.Prime ∨ q ≤ U^2 →
      count (Fin n) q ≤ C * (U:ℝ)^η := by
  obtain ⟨C,hC,hc⟩ := few_divisors (half_pos he)
  have hn : 0 ≤ 2^n * C := by have : 0 ≤ C := zero_le_one.trans hC; positivity
  refine ⟨(2^n*C+1)^2,one_le_pow₀ (by linarith),?_⟩
  intro q U hq hu hs
  have ht := Real.one_le_rpow (Nat.one_le_cast.mpr hu : (1:ℝ) ≤ U) (half_pos he).le
  rw [count,Fintype.card_fin]
  calc
    _ ≤ (2^n * (C * (U:ℝ)^(η/2)) + (U:ℝ)^(η/2))^2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add
        (mul_le_mul_of_nonneg_left (hc q U hq hu hs) (by positivity)) ht) _
    _ = _ := by
      rw [← mul_assoc,← add_one_mul,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem cover_identity (q k : ℕ) : coverFactor q k 2 =
    (5^(2*k)*32^(2*k+4):ℝ)^q.primeFactors.card * 4^(2*k+4) := by
  unfold coverFactor arcFactor
  rw [mul_pow (5^(2*k)),pow_right_comm (5:ℝ) (2*k),
    pow_right_comm (32:ℝ) (2*k+4),mul_assoc,← pow_add,mul_pow]
  exact (mul_assoc _ _ _).symm

def loss (q k : ℕ) := coverFactor q k 2 * count (Fin (k+2)) q

theorem loss_subpower (k : ℕ) (he : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q U : ℕ, 0 < q → 0 < U → q.Prime ∨ q ≤ U^2 →
      loss q k ≤ C * (U:ℝ)^η := by
  obtain ⟨C,hC,hc⟩ := count_subpower (k+2) (half_pos he)
  have hn : (1:ℝ) ≤ 5^(2*k)*32^(2*k+4) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  obtain ⟨D,hD,hd⟩ := bounded_or_prime hn (half_pos he) (show 0 < 2 by decide)
  have hw : (1:ℝ) ≤ 4^(2*k+4) := one_le_pow₀ (by norm_num)
  refine ⟨D * 4^(2*k+4) * C,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD hw) hC,?_⟩
  intro q U hq hu hs
  rw [loss,cover_identity]
  have : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ D * (U:ℝ)^(η/2) * 4^(2*k+4) * (C * (U:ℝ)^(η/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hd q U hq hu hs) (by positivity))
        (hc q U hq hu hs) (sq_nonneg _) (by positivity)
    _ = _ := by
      have hx := Real.rpow_add (show 0 < (U : ℝ) by positivity) (η / 2) (η / 2)
      rw [add_halves] at hx
      rw [hx]
      ring

end BoxMoments.Widths
