module

public import BoxMoments.Pairing.Tiles

/-!
# The four-term scale from a short-box estimate
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q H K m n : ℕ} [NeZero q] {c d : ZMod q} {A ε : ℝ}

theorem allocate_two (hh : 0 < H) (hk : 0 < K) (hm : 0 < m) (hn : 0 < n) :
    ∃ L R : ℝ, 1 ≤ L ∧ 1 ≤ R ∧ L ≤ H ∧ R ≤ K ∧ L ≤ m ∧ R ≤ n ∧
      L*R ≤ Nat.lcm m n ∧ (H : ℝ)/L * ((K : ℝ)/R) = scale₂ H K m n := by
  have h1 : ∀ i, 0 < ![H,K] i := by simp [Fin.forall_fin_two,hh,hk]
  have h2 : ∀ i, 0 < ![m,n] i := by simp [Fin.forall_fin_two,hm,hn]
  obtain ⟨L,hL,he⟩ := allocate_lcm (sides_ge_one h1) h2
  refine ⟨L 0,L 1,hL.lower 0,hL.lower 1,hL.upper 0,hL.upper 1,?_,?_,?_,?_⟩
  · simpa [vol] using hL.subset {0}
  · simpa [vol] using hL.subset {1}
  · simpa [vol,joint] using! hL.subset {0,1}
  · rw [two_scale, Fin.prod_univ_two] at he
    exact he

def Within (H K m n : ℕ) :=
  0 < H ∧ 0 < K ∧ H ≤ m ∧ K ≤ n ∧ H*K ≤ Nat.lcm m n

theorem floor_sides {L : ℝ} (hh : 1 ≤ L) (hl : L ≤ H) : ⌊L⌋₊ ≤ H :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (zero_le_one.trans hh)).trans hl)

theorem vol_floor {L R : ℝ} (hl : 1 ≤ L) (hr : 1 ≤ R) :
    vol₂ ⌊L⌋₊ ⌊R⌋₊ ≤ L*R :=
  mul_le_mul (Nat.floor_le (zero_le_one.trans hl)) (Nat.floor_le (zero_le_one.trans hr))
    (Nat.cast_nonneg _) (zero_le_one.trans hl)

theorem all_lengths (hh : 0 < H) (hk : 0 < K) (ha : 0 ≤ A) (he : 0 ≤ ε)
    (h : ∀ U V, Within U V (addOrderOf c) (addOrderOf d) →
      BoxBound c d U V (A * vol₂ U V ^ ε)) :
    BoxBound c d H K
      (9 * A * vol₂ H K ^ ε * scale₂ H K (addOrderOf c) (addOrderOf d)) := by
  obtain ⟨L,R,hl,hr,hL,hR,hm,hn,hb,hc⟩ := allocate_two hh hk (addOrderOf_pos c) (addOrderOf_pos d)
  have hd : ⌊L⌋₊ * ⌊R⌋₊ ≤ Nat.lcm (addOrderOf c) (addOrderOf d) := by
    have := (vol_floor hl hr).trans hb
    unfold vol₂ at this
    exact_mod_cast this
  have hsmall := h _ _ ⟨Nat.floor_pos.mpr hl,Nat.floor_pos.mpr hr,floor_sides hl hm,
    floor_sides hr hn,hd⟩
  have hpos : 0 ≤ vol₂ H K := by unfold vol₂; positivity
  have hv : vol₂ ⌊L⌋₊ ⌊R⌋₊ ≤ vol₂ H K :=
    (vol_floor hl hr).trans (mul_le_mul hL hR (zero_le_one.trans hr) (Nat.cast_nonneg _))
  have h1 := hsmall.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (show 0 ≤ vol₂ ⌊L⌋₊ ⌊R⌋₊ by unfold vol₂; positivity) hv he) ha)
  apply (tile hl hr hL hR (by positivity) h1).mono
  rw [hc]
  exact le_of_eq (by ring)

end BoxMoments.Pairing
