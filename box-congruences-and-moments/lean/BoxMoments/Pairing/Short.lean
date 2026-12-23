module

public import BoxMoments.Pairing.Strict

/-!
# Shortening a tile at a polynomially bounded modulus
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

variable {q H K : ℕ} {ε γ : ℝ}

theorem vol_ge_one (hh : 0 < H) (hk : 0 < K) : 1 ≤ vol₂ H K :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hh) (Nat.one_le_cast.mpr hk)

theorem short_cost (hh : 0 < H) (hk : 0 < K) (h : q ≤ (H*K)^2)
    (hg : 0 < γ) (he : 3*γ ≤ ε) :
    ((H : ℝ)/(H : ℝ)^(1-γ) * ((K : ℝ)/(K : ℝ)^(1-γ))) * (q : ℝ)^γ ≤ vol₂ H K ^ ε := by
  have hp := vol_ge_one hh hk
  have hr : 0 < vol₂ H K := zero_lt_one.trans_le hp
  have hq : (q : ℝ) ≤ vol₂ H K ^ 2 := by unfold vol₂; exact_mod_cast h
  rw [div_mul_div_comm, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  change (vol₂ H K / vol₂ H K ^ (1-γ)) * (q : ℝ)^γ ≤ _
  rw [Real.rpow_sub hr, Real.rpow_one, div_div_cancel₀ hr.ne']
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq hg.le)
    (by positivity)).trans ?_
  rw [← Real.rpow_two, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

def SmallModuli : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (c d : ZMod q) (H K : ℕ), Full c d → Within H K (addOrderOf c) (addOrderOf d) →
    q ≤ (H*K)^2 → BoxBound c d H K (A * vol₂ H K ^ ε)

theorem small_moduli (h : StrictBoxes) : SmallModuli := by
  intro ε he
  let γ := min (ε/3) (1/8)
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hge : 3*γ ≤ ε := by have : γ ≤ ε/3 := min_le_left _ _; linarith
  obtain ⟨A,hA,ha⟩ := h _ _ hg hg' hg
  refine ⟨9*A, one_le_mul_of_one_le_of_one_le (by norm_num) hA, ?_⟩
  intro q inst hq c d H K hf hw hM
  obtain ⟨hh,hk,hm,hn,hb⟩ := hw
  rw [show Nat.lcm (addOrderOf c) (addOrderOf d) = q from hf] at hb
  let L := (H : ℝ)^(1-γ)
  let R := (K : ℝ)^(1-γ)
  have hg1 : 0 ≤ 1-γ := by linarith
  have hg2 : 1-γ ≤ 1 := by linarith
  have hl : 1 ≤ L := Real.one_le_rpow (Nat.one_le_cast.mpr hh) hg1
  have hr : 1 ≤ R := Real.one_le_rpow (Nat.one_le_cast.mpr hk) hg1
  have hL : L ≤ H := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hh) hg2
  have hR : R ≤ K := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hk) hg2
  have hv : vol₂ ⌊L⌋₊ ⌊R⌋₊ ≤ (q : ℝ)^(1-γ) := by
    refine (vol_floor hl hr).trans ?_
    unfold L R
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) hg1
  have hs := ha q hq _ _ _ _ hf (Nat.floor_pos.mpr hl) (Nat.floor_pos.mpr hr)
    ((floor_sides hl hL).trans hm) ((floor_sides hr hR).trans hn) hv
  have ha' := zero_lt_one.trans_le hA
  refine (tile hl hr hL hR (by positivity) hs).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (short_cost hh hk hM hg hge)
    (show 0 ≤ 9*A by positivity))
  unfold L R
  ring

end BoxMoments.Pairing
