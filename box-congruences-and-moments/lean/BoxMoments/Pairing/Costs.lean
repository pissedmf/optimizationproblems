module

public import BoxMoments.Pairing.Quotients

/-!
# The three finite costs of one round

Split the exponent evenly among the degree and divisor pairs, the
finite local alphabets and the number of exact rational quotients.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

open Patch

variable {q B C D A N₀ : ℕ} {γ ε : ℝ}

structure Costs (q B C D A N₀ : ℕ) (γ ε : ℝ) : Prop where
  keys : ((Key.grid q D).card : ℝ) ≤ (q : ℝ)^ε
  labels : (↑(B^q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ)^ε
  fixed : (↑(2*C*A^2 : ℕ) : ℝ) ≤ (q : ℝ)^(γ/2)
  minimum : (N₀ : ℝ) ≤ (q : ℝ)^(γ/2)

theorem grid_subpower (D : ℕ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, 0 < q → M ≤ q → ((Key.grid q D).card : ℝ) ≤ (q : ℝ)^ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨L,_,hl⟩ := divisor_subpower hδ
  obtain ⟨M,hM⟩ := power_threshold hδ (((D : ℝ)+1)^2 * L^2)
  refine ⟨M,fun q hq hn => ?_⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr (Key.grid_size q D)
  push_cast at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hl q hq) 2) (sq_nonneg _)).trans ?_)
  calc
    _ = ((D : ℝ)+1)^2 * L^2 * ((q : ℝ)^(ε/3))^2 := by ring
    _ ≤ (q : ℝ)^(ε/3) * ((q : ℝ)^(ε/3))^2 :=
      mul_le_mul_of_nonneg_right (hM q hn).le (sq_nonneg _)
    _ = _ := by
      rw [← pow_succ',← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      push_cast
      ring_nf

theorem code_subpower (hb : 0 < B) (he : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, 0 < q → M ≤ q → (↑(B^q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ)^ε := by
  have hδ : 0 < ε/2 := by positivity
  obtain ⟨L,_,hl⟩ := omega_subpower (Nat.one_le_cast.mpr hb) hδ
  obtain ⟨M,hM⟩ := power_threshold hδ L
  refine ⟨M,fun q hq hn => ?_⟩
  rw [Nat.cast_pow]
  refine (hl _ hq).trans ((mul_le_mul_of_nonneg_right (hM _ hn).le (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by positivity),add_halves]

theorem costs (C D A N₀ : ℕ) (hb : 0 < B) (hg : 0 < γ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, 0 < q → M ≤ q → Costs q B C D A N₀ γ ε := by
  obtain ⟨M₁,h₁⟩ := grid_subpower D he
  obtain ⟨M₂,h₂⟩ := code_subpower hb he
  obtain ⟨M₃,h₃⟩ := power_threshold (show 0 < γ/2 by positivity) (↑(2*C*A^2 : ℕ))
  obtain ⟨M₄,h₄⟩ := power_threshold (show 0 < γ/2 by positivity) N₀
  exact ⟨max (max M₁ M₂) (max M₃ M₄), fun q hq hn =>
    ⟨h₁ _ hq (by omega),h₂ _ hq (by omega),(h₃ _ (by omega)).le,(h₄ _ (by omega)).le⟩⟩

end BoxMoments.Pairing
