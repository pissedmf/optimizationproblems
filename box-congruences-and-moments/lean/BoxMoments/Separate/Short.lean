module

public import BoxMoments.Separate.Scale

/-!
# Shortening at a polynomially bounded modulus

This version permits moduli up to the fourth power of the volume.
It leaves enough room to select a divisor above the volume squared.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Patch

variable {q H K F : ℕ} {ε γ : ℝ}

theorem power_cost (hh : 0 < H) (hk : 0 < K) (hq : q ≤ (H*K)^4) (hg : 0 < γ) :
    (q:ℝ)^γ ≤ vol₂ H K ^ (4*γ) := by
  have hv : (q:ℝ) ≤ vol₂ H K ^ 4 := by unfold vol₂; exact_mod_cast hq
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hv hg.le).trans_eq ?_
  rw [← Real.rpow_natCast_mul (zero_le_one.trans (vol_ge_one hh hk))]
  norm_num

theorem shorten (hh : 0 < H) (hk : 0 < K) (hq : q ≤ (H*K)^4) (hg : 0 < γ)
    (hp : 0 < q) (hv : H*K*F ≤ q) :
    (H:ℝ)^(1-4*γ) * (K:ℝ)^(1-4*γ) * F ≤ (q:ℝ)^(1-γ) := by
  have h := power_cost hh hk hq hg
  have hm := zero_lt_one.trans_le (vol_ge_one hh hk)
  have hm' : vol₂ H K * F ≤ q := by unfold vol₂; exact_mod_cast hv
  have hp' := (Nat.cast_pos (α := ℝ)).mpr hp
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  change vol₂ H K ^ (1-4*γ) * F ≤ _
  rw [Real.rpow_sub hm,Real.rpow_sub hp',Real.rpow_one,Real.rpow_one,div_mul_eq_mul_div]
  exact div_le_div₀ hp'.le hm' (by positivity) h

theorem short_cost (hh : 0 < H) (hk : 0 < K) (hq : q ≤ (H*K)^4)
    (hg : 0 < γ) (he : 8*γ ≤ ε) :
    ((H:ℝ)/(H:ℝ)^(1-4*γ) * ((K:ℝ)/(K:ℝ)^(1-4*γ))) * (q:ℝ)^γ ≤ vol₂ H K ^ ε := by
  have hv := vol_ge_one hh hk
  have hm := zero_lt_one.trans_le hv
  rw [div_mul_div_comm, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  change (vol₂ H K / vol₂ H K ^ (1-4*γ)) * (q:ℝ)^γ ≤ _
  rw [Real.rpow_sub hm, Real.rpow_one, div_div_cancel₀ hm.ne']
  refine (mul_le_mul_of_nonneg_left (power_cost hh hk hq hg) (by positivity)).trans ?_
  rw [← Real.rpow_add hm]
  exact Real.rpow_le_rpow_of_exponent_le hv (by linarith)

theorem polynomial (hb : IntegralSupply 2) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
      H ≤ addOrderOf c → K ≤ addOrderOf d → H*K*extra c d ≤ q →
      q ≤ (H*K)^4 → BoxBound c d H K (A * vol₂ H K ^ ε) := by
  let γ := min (ε/8) (1/8)
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ ≤ 1/8 := min_le_right _ _
  have hge : 8*γ ≤ ε := by have : γ ≤ ε/8 := min_le_left _ _; linarith
  obtain ⟨A,hA,ha⟩ := strict_boxes hb hg hg
  refine ⟨9*A, one_le_mul_of_one_le_of_one_le (by norm_num) hA, ?_⟩
  intro q inst hq c d H K hf hh hk hm hn hv hM
  let L := (H:ℝ)^(1-4*γ)
  let R := (K:ℝ)^(1-4*γ)
  have hg1 : 0 ≤ 1-4*γ := by linarith
  have hg2 : 1-4*γ ≤ 1 := by linarith
  have hl : 1 ≤ L := Real.one_le_rpow (Nat.one_le_cast.mpr hh) hg1
  have hr : 1 ≤ R := Real.one_le_rpow (Nat.one_le_cast.mpr hk) hg1
  have hL : L ≤ H := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hh) hg2
  have hR : R ≤ K := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hk) hg2
  have hh' := (mul_le_mul_of_nonneg_right (vol_floor hl hr) (Nat.cast_nonneg (extra c d))).trans
    (shorten hh hk hM hg (NeZero.pos q) hv)
  have hs := ha q hq c d _ _ hf (Nat.floor_pos.mpr hl) (Nat.floor_pos.mpr hr)
    ((floor_sides hl hL).trans hm) ((floor_sides hr hR).trans hn) hh'
  have ha' := zero_lt_one.trans_le hA
  refine (tile hl hr hL hR (by positivity) hs).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (short_cost hh hk hM hg hge)
    (show 0 ≤ 9*A by positivity))
  unfold L R
  ring

end BoxMoments.Separate
