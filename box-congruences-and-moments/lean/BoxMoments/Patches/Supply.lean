module

public import BoxMoments.Patches.Assemble
public import BoxMoments.Patches.Values
public import BoxMoments.Arithmetic.Subpower

/-!
# From rational polynomials on integer nodes to integral patches
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

def ModelSupply (d : ℕ) : Prop :=
  ∀ γ α : ℝ, 0 < γ → 0 < α → ∃ D A N₀ : ℕ, ∀ B : Problem,
    N₀ ≤ B.N → B.Valid d γ → (B.N : ℝ)^α ≤ B.E.card →
    ∃ F : Model B D, F.M ≤ B.N^A ∧ (B.N : ℝ)^(α/2) ≤ F.nodes.card

theorem retain_power {α : ℝ} {N R S C : ℕ} (hn : 0 < N)
    (hs : (N : ℝ)^(α/2) ≤ S) (hc : (C : ℝ) ≤ (N : ℝ)^(α/4)) (hr : S ≤ C * R) :
    (N : ℝ)^(α/4) ≤ R := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h (α/4))
  rw [← Real.rpow_add h, show α/4 + α/4 = α/2 by ring]
  refine hs.trans ((Nat.cast_le.mpr hr).trans ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

theorem integral_of_model {d : ℕ} (h : ModelSupply d) : IntegralSupply d := by
  intro γ α hγ hα
  obtain ⟨D,A,N₀,he⟩ := h γ α hγ hα
  let L := Model.cap d D ^ (d+3)
  have hl : 1 ≤ (L : ℝ) := by
    apply Nat.one_le_cast.mpr
    exact Nat.pow_pos (Nat.succ_pos _)
  obtain ⟨C,_,hc⟩ := bounded_or_prime hl (show 0 < α/8 by positivity) (Nat.succ_pos A)
  obtain ⟨N₁,hc'⟩ := power_threshold (show 0 < α/8 by positivity) C
  obtain ⟨N₂,hd⟩ := power_threshold (show 0 < α/4 by positivity) (↑(D+1 : ℕ))
  refine ⟨D,realCost D,max N₀ (max N₁ N₂),?_⟩
  intro B hn hv hb
  obtain ⟨F,hm,hbig⟩ := he B (by omega) hv hb
  have hp := Nat.lt_trans Nat.one_pos hv.large
  have hpos : (0 : ℝ) < B.N := by exact_mod_cast hp
  have hM := (Nat.mul_le_mul_left B.N hm).trans_eq (pow_succ' _ _).symm
  have hcost : (↑(L ^ (B.N*F.M).primeFactors.card) : ℝ) ≤ (B.N : ℝ)^(α/4) := by
    rw [Nat.cast_pow]
    refine (hc _ _ (Nat.mul_pos hp F.positive) hp (.inr hM)).trans ?_
    refine (mul_le_mul_of_nonneg_right (hc' B.N (by omega)).le
      (Real.rpow_pos_of_pos hpos (α/8)).le).trans_eq ?_
    rw [← Real.rpow_add hpos]
    ring_nf
  obtain ⟨s,hs,hcard,hg⟩ := F.common hv
  have hkeep := retain_power hp hbig hcost hcard
  have hcount : D+1 < s.card := Nat.cast_lt.mp ((hd _ (by omega)).trans_le hkeep)
  obtain ⟨W,hw⟩ := F.produce hv hs (by omega) (by omega) hg
  exact ⟨W,hw.symm ▸ hkeep⟩

end BoxMoments.Patch
