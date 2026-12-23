module

public import BoxMoments.Sharpness.Shift
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A subpower estimate by comparison with a factorial

For large primes compare the cost raised to H with the actual p-part
of H!. We only need the first term of Legendre's formula. The argument
avoids a prime-counting estimate or a Mertens theorem.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace BoxMoments.Sharpness

theorem copies {p H : ℕ} (hp : p.Prime) (h : p ≤ H) :
    H ≤ 2 * p * H.factorial.factorization p := by
  have hv : H / p ≤ H.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p H + 2) (by omega)]
    simpa using (single_le_sum (f := fun i => H / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p H + 2) by simp))
  have ht := Nat.div_pos h hp.pos
  calc
    H ≤ p * (H / p + 1) := (Nat.lt_mul_div_succ H hp.pos).le
    _ ≤ p * (2 * H.factorial.factorization p) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem log_cost {p H : ℕ} (hp : p.Prime) (h : p ≤ H) :
    H * log (cost p) ≤ 4 * H.factorial.factorization p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  let n : ℝ := H.factorial.factorization p
  have hc : (H : ℝ) ≤ 2 * p * n := by
    dsimp [n]
    exact_mod_cast copies hp h
  have hb : 2 * (p : ℝ) ≤ 4 * (p - 1 : ℝ) := by linarith
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have he : log (cost p) ≤ 1 / ((p : ℝ) - 1) := by
    refine (log_le_sub_one_of_pos (zero_lt_one.trans_le (cost_bounds hp).1)).trans ?_
    rw [cost, div_sub_one h1.ne', sub_sub_cancel]
  calc
    (H : ℝ) * log (cost p) ≤ H * (1 / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ ≤ 4 * n := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ h1]
      exact hc.trans ((mul_le_mul_of_nonneg_right hb hn).trans_eq (by ring))

theorem factor_bound (H : ℕ) :
    ∑ p ∈ H.factorial.primeFactors,
      (H.factorial.factorization p : ℝ) * log p ≤ H * log H := by
  have hp (p : ℕ) (h : p ∈ H.factorial.primeFactors) :
      (p : ℝ) ^ H.factorial.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)
  have he : (H.factorial : ℝ) =
      ∏ p ∈ H.factorial.primeFactors, (p : ℝ) ^ H.factorial.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization H.factorial_ne_zero
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos H))
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorial_le_pow H))
  rw [he, log_prod hp, Nat.cast_pow, log_pow] at hl
  simpa only [log_pow] using hl

/-- All factors below the cutoff can be paid for at unit cost log 2. -/
theorem product_bound {ε : ℝ} (he : 0 < ε) (B : ℕ) (hb : exp (4 / ε) ≤ B)
    {H : ℕ} (hH : 0 < H) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    product s H ≤ (2 : ℝ)^B * (H : ℝ)^ε := by
  let t := s.filter (· ≤ H)
  let a := t.filter (· < B)
  let b := t.filter (fun p => ¬ p < B)
  have ht (p) (hp : p ∈ t) := hs p (mem_filter.mp hp).1
  have ha : a ⊆ range B := fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have ha' : (∑ p ∈ a, log (cost p)) ≤ B * log 2 := by
    have hx : a.card ≤ B := (card_le_card ha).trans_eq (card_range _)
    calc
      _ ≤ ∑ _ ∈ a, log 2 := sum_le_sum (fun p hp =>
        log_le_log (zero_lt_one.trans_le (cost_bounds (ht p (mem_filter.mp hp).1)).1)
          (cost_bounds (ht p (mem_filter.mp hp).1)).2)
      _ = (a.card : ℝ) * log 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (log_nonneg (by norm_num))
  have hb' : b ⊆ H.factorial.primeFactors := by
    intro p hp
    have h := (mem_filter.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨ht p h, Nat.dvd_factorial (ht p h).pos
      (mem_filter.mp h).2, H.factorial_ne_zero⟩
  have hb'' : (∑ p ∈ b, log (cost p)) ≤ ε * log H := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0 : ℝ) < H)
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ b, ε * (H.factorial.factorization p * log p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h, hl⟩ := mem_filter.mp hp
        have hl' : exp (4 / ε) ≤ p := hb.trans (Nat.cast_le.mpr (le_of_not_gt hl))
        have hi := (div_le_iff₀ he).mp ((le_log_iff_exp_le
          (Nat.cast_pos.mpr (ht p h).pos)).mpr hl')
        exact (log_cost (ht p h) (mem_filter.mp h).2).trans
          ((mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)).trans_eq (by ring))
      _ ≤ ∑ p ∈ H.factorial.primeFactors, ε * (H.factorial.factorization p * log p) :=
        sum_le_sum_of_subset_of_nonneg hb' fun p _ _ => mul_nonneg he.le
          (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (factor_bound H) he.le).trans_eq (by ring)
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  apply (log_le_log_iff (zero_lt_one.trans_le (product_one hs H)) (by positivity)).mp
  have hp (p) (h : p ∈ t) := (zero_lt_one.trans_le (cost_bounds (ht p h)).1).ne'
  unfold product
  rw [log_prod hp, log_mul (by positivity) (by positivity), log_pow, log_rpow hH',
    ← sum_filter_add_sum_filter_not t (· < B)]
  exact add_le_add ha' hb''

end BoxMoments.Sharpness
