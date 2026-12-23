module

public import BoxMoments.Patches.Distinct

/-!
# Subpower many rational values

This gives the full quantitative implication from integral extraction
(Lemma 9.2) to the rational-value bound (Lemma 9.3). The signed box is
enlarged by a factor at most nine, absorbed using half the exponent gap.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Patch

theorem power_threshold {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → C < (n : ℝ)^δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((max 0 C) ^ δ⁻¹)
  refine ⟨M, fun n hn => ?_⟩
  have hc : 0 ≤ max 0 C := le_max_left _ _
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hc _)
    (hM.trans_le (Nat.cast_le.mpr hn)) hd
  rw [Real.rpow_inv_rpow hc hd.ne'] at h
  exact (le_max_right _ _).trans_lt h

theorem absorb {C U V N : ℕ} {η : ℝ} (hn : 1 < N) (hC : (C : ℝ) < (N : ℝ)^(η/2))
    (h : (U : ℝ) * V ≤ (N : ℝ)^(1-η)) :
    ((↑(C * U * V) : ℝ)) < (N : ℝ)^(1-η/2) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, show 1-η/2 = η/2 + (1-η) by ring,
    Real.rpow_add hp]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg C)).trans_lt
    (mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hp _))

/-- Uniform form of the subpower conclusion. For each positive loss
exponent the constant can be taken equal to one beyond a fixed threshold. -/
def FewValues (b c : ℕ) : Prop :=
  ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ M : ℕ, ∀ N U V : ℕ, M ≤ N →
    (U : ℝ) * V ≤ (N : ℝ)^(1-η) → ∀ u : ℤ, IsUnit (u : ZMod N) →
    ∀ s : Finset (ℤ × ℤ), (∀ z ∈ s, admissible N b c U V u z) →
    ((s.image (ratio b c)).card : ℝ) < (N : ℝ)^ε

theorem rational_values {b c : ℕ} (hbc : b.Coprime c)
    (h : IntegralSupply (max b c)) : FewValues b c := by
  intro η ε hη hε
  have hd : 0 < η/2 := by positivity
  obtain ⟨D,A,M,hp⟩ := h (η/2) ε hd hε
  let B := factor b c D * (3*A+1)^2
  obtain ⟨M',ht⟩ := power_threshold hd (↑(max 9 B))
  refine ⟨max 2 (max M M'), ?_⟩
  intro N U V hN huv u hu s hs
  have hn : 1 < N := by omega
  have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
  obtain ⟨t, ht', hi, he⟩ := representatives s (ratio b c)
  rw [← he]
  by_contra! hbig
  have ht'' : t.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((Real.rpow_pos_of_pos (zero_lt_one.trans hn') ε).trans_le hbig))
  have hgood := fun z hz => hs z (ht' hz)
  obtain ⟨hU,hV⟩ := positive_sides hn hgood ht''
  have hT := ht N (by omega)
  have h9 := absorb hn ((Nat.cast_le.mpr (le_max_left 9 B)).trans_lt hT) huv
  have hc := absorb hn ((Nat.cast_le.mpr (le_max_right 9 B)).trans_lt hT) huv
  have hvol : ((2*U+1 : ℕ) : ℝ) * (↑(2*V+1 : ℕ) : ℝ) ≤ (N : ℝ)^(1-η/2) := by
    refine le_trans ?_ h9.le
    rw [← Nat.cast_mul, Nat.cast_le]
    refine (Nat.mul_le_mul (show 2*U+1 ≤ 3*U by omega) (show 2*V+1 ≤ 3*V by omega)).trans_eq ?_
    ring
  have hsmall : B * U * V < N := by
    have hlt := hc.trans (Real.rpow_lt_rpow_of_exponent_lt hn' (show 1-η/2 < 1 by linarith))
    rw [Real.rpow_one] at hlt
    exact_mod_cast hlt
  obtain ⟨W,hw⟩ := hp _ (show M ≤ N by omega)
    (valid_power hbc hn hu hvol hgood) hbig
  have hle := patch_card_le hn hgood hi W hsmall
  exact (Real.one_lt_rpow hn' (show 0 < ε/4 by positivity)).not_ge
    (hw.trans (Nat.cast_le_one.mpr hle))

end BoxMoments.Patch
