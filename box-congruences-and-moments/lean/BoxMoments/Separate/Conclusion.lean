module

public import BoxMoments.Separate.Selection
public import BoxMoments.Moments.Two

/-!
# Separate coordinate bound for all intervals

Only the degree-two patch theorem is used, together with the strict
multiaffine estimate in dimension two for the large prime case.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Patch

variable {q H K : ℕ} [NeZero q] {c d : ZMod q} {ε : ℝ}

theorem full (hb : IntegralSupply 2) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1))
    (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
      BoxBound c d H K (A * vol₂ H K ^ ε * scale' H K c d) := by
  obtain ⟨A,hA,ha⟩ := short_boxes hb hp he
  refine ⟨9*A,one_le_mul_of_one_le_of_one_le (by norm_num) hA,?_⟩
  intro q inst c d H K hf hh hk
  obtain ⟨L,R,hl,hr,hL,hR,hm,hn,hb,hc⟩ := allocate hf hh hk
  have hd : ⌊L⌋₊ * ⌊R⌋₊ * extra c d ≤ q := by
    have := (mul_le_mul_of_nonneg_right (vol_floor hl hr) (Nat.cast_nonneg _)).trans hb
    unfold vol₂ at this
    exact_mod_cast this
  have hsmall := ha q c d _ _ hf (Nat.floor_pos.mpr hl) (Nat.floor_pos.mpr hr)
    (floor_sides hl hm) (floor_sides hr hn) hd
  have hpos := zero_le_one.trans (vol_ge_one hh hk)
  have hv : vol₂ ⌊L⌋₊ ⌊R⌋₊ ≤ vol₂ H K :=
    (vol_floor hl hr).trans (mul_le_mul hL hR (zero_le_one.trans hr) (Nat.cast_nonneg _))
  have hA' := zero_le_one.trans hA
  have h1 := hsmall.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (show 0 ≤ vol₂ ⌊L⌋₊ ⌊R⌋₊ by unfold vol₂; positivity) hv he.le) hA')
  apply (tile hl hr hL hR (by positivity) h1).mono
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hc (by positivity))

theorem joint_dvd (c d : ZMod q) : Nat.lcm (addOrderOf c) (addOrderOf d) ∣ q :=
  Nat.lcm_dvd (conductor_dvd _) (conductor_dvd _)

/-- First divide out the common factor, then evaluate the local loss. -/
def adjusted (H K : ℕ) (c d : ZMod q) :=
  scale' H K (Compress.coeff (joint_dvd c d) c) (Compress.coeff (joint_dvd c d) d)

theorem two_lists (hb : IntegralSupply 2) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1))
    (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c d : ZMod q) (H K : ℕ), 0 < H → 0 < K →
      BoxBound c d H K (A * vol₂ H K ^ ε * adjusted H K c d) := by
  obtain ⟨A,hA,ha⟩ := full hb hp he
  refine ⟨A,hA,?_⟩
  intro q inst c d H K hh hk
  let r := Nat.lcm (addOrderOf c) (addOrderOf d)
  have : NeZero r := ⟨(Nat.lcm_pos (addOrderOf_pos c) (addOrderOf_pos d)).ne'⟩
  have hc : addOrderOf c ∣ r := Nat.dvd_lcm_left _ _
  have hd : addOrderOf d ∣ r := Nat.dvd_lcm_right _ _
  apply BoxBound.pull (joint_dvd c d) hc hd
  exact ha r _ _ _ _ (by rw [Full,Compress.order _ hc,Compress.order _ hd]) hh hk

end BoxMoments.Separate
