module

public import BoxMoments.Arithmetic.Subpower

/-!
# Divisor costs for the local strata

Bernoulli's inequality bounds a single factor b+1 by a fixed constant
times a small power of p^b. For the product, absorb the constant at each
prime using the finite-small-primes estimate.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

theorem linear_subpower {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p b : ℕ, 2 ≤ p → (b : ℝ) + 1 ≤ C * ((p : ℝ)^b)^η := by
  let u := (2 : ℝ)^η - 1
  have hu : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
  let C := max 1 u⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have hCu : 1 ≤ C * u := by
    rw [← div_le_iff₀ hu, one_div]
    exact le_max_right _ _
  refine ⟨C, hC, fun p b hp => ?_⟩
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h := one_add_mul_le_pow (show -2 ≤ u by linarith) b
  have hl : 1 + u ≤ (p : ℝ)^η := by
    dsimp [u]
    rw [add_sub_cancel]
    exact Real.rpow_le_rpow (by norm_num) hp' he.le
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (b : ℝ) η,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (pow_le_pow_left₀ (by positivity) hl _)) (zero_le_one.trans hC))
  nlinarith [mul_le_mul_of_nonneg_left hCu (Nat.cast_nonneg (α := ℝ) b)]

theorem strata_subpower {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ (M : ℕ) (P : Finset ℕ) (b : ℕ → ℕ), 0 < M →
      (∀ p ∈ P, 2 ≤ p) → (∀ p ∈ P, 0 < b p) → (∏ p ∈ P, p^b p) ≤ M^4 →
      ((∏ p ∈ P, (b p + 1) : ℕ) : ℝ) ≤ D * (M : ℝ)^η := by
  let δ := η / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC, h⟩ := linear_subpower hd
  obtain ⟨D, hD, hf⟩ := factor_per_prime hC hd
  refine ⟨max 2 D, le_max_left _ _, ?_⟩
  intro M P b hM hp hb ht
  have hP (p : ℕ) (h : p ∈ P) : 0 < p := lt_of_lt_of_le (by decide) (hp p h)
  have h1 := prod_le_prod₀ (s := P) (fun p _ => by positivity : ∀ p ∈ P, 0 ≤ (b p : ℝ) + 1)
    (fun p hpp => h _ (b p) (hp p hpp))
  rw [prod_mul_distrib, prod_const, prod_rpow _ _ (fun p => pow_nonneg (Nat.cast_nonneg p) _)] at h1
  have hle : (∏ p ∈ P, p) ≤ ∏ p ∈ P, p^b p :=
    prod_le_prod fun p hpp => Nat.le_self_pow (hb p hpp).ne' p
  have h2 := (hf _ hP).trans (mul_le_mul (le_max_right 2 D)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hle.trans ht)) hd.le)
    (by positivity) (by positivity))
  have h3 : (∏ p ∈ P, (p : ℝ)^b p)^δ ≤ ((M^4 : ℕ) : ℝ)^δ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) hd.le
  rw [Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  refine h1.trans ((mul_le_mul h2 h3 (by positivity) (by positivity)).trans ?_)
  rw [mul_assoc, ← Real.rpow_add (by positivity), Nat.cast_pow, ← Real.rpow_natCast_mul
    (Nat.cast_nonneg _), show (↑(4 : ℕ) : ℝ) * (δ + δ) = η by unfold δ; push_cast; ring]

/-- Stop at the first crossing of U or exhaust the finite family. -/
theorem product_cut (P : Finset ℕ) (f : ℕ → ℕ) {U : ℕ} (hU : 0 < U)
    (hf : ∀ p ∈ P, f p ≤ U) :
    ∃ S ⊆ P, (∏ p ∈ S, f p) ≤ U^2 ∧ (S = P ∨ U ≤ ∏ p ∈ S, f p) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by rw [prod_empty]; exact Nat.pow_pos hU, Or.inl rfl⟩
  | @insert p P hp ih =>
    obtain ⟨S, hs, hu, h⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    by_cases hr : U ≤ ∏ i ∈ S, f i
    · exact ⟨S, hs.trans (subset_insert _ _), hu, Or.inr hr⟩
    have he := h.resolve_right hr
    subst S
    refine ⟨insert p P, Subset.rfl, ?_, Or.inl rfl⟩
    rw [prod_insert hp, sq]
    exact Nat.mul_le_mul (hf _ (mem_insert_self _ _)) (le_of_not_ge hr)

end BoxMoments
