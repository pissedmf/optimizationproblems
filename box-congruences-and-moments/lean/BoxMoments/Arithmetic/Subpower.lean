module

public import BoxMoments.Counting.Tiles
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Subpower costs and a divisor near a prescribed scale
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

/-- A bounded factor per prime costs a subpower of the product.
The same proof works for an arbitrary set of distinct positive integers. -/
theorem factor_per_prime {B η : ℝ} (hB : 1 ≤ B) (he : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
      B ^ s.card ≤ D * ((∏ p ∈ s, p : ℕ) : ℝ) ^ η := by
  let N := ⌈B ^ η⁻¹⌉₊
  have hb := zero_lt_one.trans_le hB
  refine ⟨B ^ N, one_le_pow₀ hB, ?_⟩
  intro s hs
  have h (p : ℕ) (hp : p ∈ s) :
      B ≤ (if p ∈ range N then B else 1) * (p : ℝ)^η := by
    split_ifs with h
    · have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (hs p hp)
      exact le_mul_of_one_le_right hb.le (Real.one_le_rpow hp' he.le)
    · rw [one_mul]
      have hnp : N ≤ p := le_of_not_gt (mt mem_range.mpr h)
      have hl : B ^ η⁻¹ ≤ (p : ℝ) :=
        (Nat.le_ceil (B ^ η⁻¹)).trans (Nat.cast_le.mpr hnp)
      have ht := Real.rpow_le_rpow (by positivity) hl he.le
      rwa [Real.rpow_inv_rpow hb.le he.ne'] at ht
  have ht := prod_le_prod₀ (s := s) (fun _ _ => hb.le) h
  rw [prod_const, prod_mul_distrib, prod_ite_mem s (range N) (fun _ => B), prod_const,
    prod_rpow _ _ (fun p => Nat.cast_nonneg p), ← Nat.cast_prod] at ht
  have hc : (s ∩ range N).card ≤ N := (card_le_card inter_subset_right).trans_eq (card_range N)
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hc) (by positivity))

theorem omega_subpower {B η : ℝ} (hB : 1 ≤ B) (he : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ q : ℕ, 0 < q →
      B ^ q.primeFactors.card ≤ D * (q : ℝ) ^ η := by
  obtain ⟨D, hD, hd⟩ := factor_per_prime hB he
  refine ⟨D, hD, fun q hq => ?_⟩
  exact (hd _ fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))) he.le)
      (zero_le_one.trans hD))

/-- Absorb the entire label cost for a polynomially bounded modulus or one prime. -/
theorem bounded_or_prime {B η : ℝ} (hB : 1 ≤ B) (he : 0 < η) {a : ℕ} (ha : 0 < a) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ q H : ℕ, 0 < q → 0 < H → (q.Prime ∨ q ≤ H^a) →
      B ^ q.primeFactors.card ≤ D * (H : ℝ) ^ η := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  obtain ⟨D, hD, hd⟩ := omega_subpower hB (div_pos he ha')
  refine ⟨max B D, hB.trans (le_max_left _ _), ?_⟩
  intro q H hq hh h
  rcases h with hp | hq'
  · rw [hp.primeFactors, card_singleton, pow_one]
    exact (le_max_left B D).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hB.trans (le_max_left _ _)))
        (Real.one_le_rpow (Nat.one_le_cast.mpr hh) he.le))
  · refine (hd q hq).trans (mul_le_mul (le_max_right _ _) ?_ (by positivity)
      (zero_le_one.trans (hB.trans (le_max_left _ _))))
    have ht := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_le.mpr hq')
      (div_pos he ha').le
    rwa [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ ha'.ne'] at ht

/-- The least divisor reaching U is prime or a product of two smaller divisors. -/
theorem divisor_near {q U : ℕ} (hU : 2 ≤ U) (hq : U ≤ q) :
    ∃ r : ℕ, r ∣ q ∧ U ≤ r ∧ (r.Prime ∨ r ≤ U^2) := by
  have hex : ∃ r : ℕ, r ∣ q ∧ U ≤ r := ⟨q, dvd_refl _, hq⟩
  let r := Nat.find hex
  have hr : r ∣ q ∧ U ≤ r := Nat.find_spec hex
  have hmin (m : ℕ) (hm : m ∣ r) (ht : m < r) : m < U := by
    by_contra! h
    exact (not_le_of_gt ht) (Nat.find_min' hex ⟨hm.trans hr.1, h⟩)
  refine ⟨r, hr.1, hr.2, ?_⟩
  by_cases hp : r.Prime
  · exact Or.inl hp
  obtain ⟨m, hm, h2, ht⟩ := (Nat.not_prime_iff_exists_dvd_lt (hU.trans hr.2)).mp hp
  have hsmall := hmin m hm ht
  have hrest := hmin (r / m) (Nat.div_dvd_of_dvd hm) (Nat.div_lt_self (by omega) h2)
  right
  rw [sq]
  exact (Nat.mul_div_cancel' hm).symm.le.trans (Nat.mul_le_mul hsmall.le hrest.le)

/-- Includes the cases U = 1 and q below the requested scale. -/
theorem select_modulus {q U : ℕ} (hq : 1 < q) :
    ∃ r : ℕ, r ∣ q ∧ 1 < r ∧ (r.Prime ∨ r ≤ U^2) ∧ (r = q ∨ U ≤ r) := by
  by_cases h : q ≤ U^2
  · exact ⟨q, dvd_refl _, hq, Or.inr h, Or.inl rfl⟩
  by_cases hu : 2 ≤ U
  · have huq : U ≤ q := (Nat.le_self_pow (by decide) U).trans (le_of_not_ge h)
    obtain ⟨r, hr, hur, hsmall⟩ := divisor_near hu huq
    exact ⟨r, hr, hu.trans hur, hsmall, Or.inr hur⟩
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  exact ⟨q.minFac, Nat.minFac_dvd _, hp.one_lt, Or.inl hp, Or.inr (by have := hp.one_lt; omega)⟩

end BoxMoments
