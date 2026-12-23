module

public import BoxMoments.Pairing.Iteration
public import BoxMoments.Moments.Two

/-!
# A sufficient unweighted covering statement for the sharp two-list moment
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

structure Tile {q : ℕ} (c d : ZMod q) (H K : ℕ) (γ : ℝ) : Prop where
  large : 1 < q
  full : Full c d
  first : 0 < H
  second : 0 < K
  left : H ≤ addOrderOf c
  right : K ≤ addOrderOf d
  small : vol₂ H K ≤ (q : ℝ)^(1-γ)

/-- A statement about finite sets only. The same layer theorem is used
on every edge, with arbitrary restrictions of the original supports. -/
def OneRound : Prop :=
  ∀ γ ζ : ℝ, 0 < γ → γ < 1/4 → 0 < ζ →
    ∃ N : ℕ, ∀ (q : ℕ) [NeZero q], N ≤ q →
      ∀ (c d : ZMod q) (H K : ℕ), Tile c d H K γ →
        ∀ x y : ℤ, ∀ a b, Ordered c d a b →
          Layers (units q x H) (units q y K) c d a b ((q : ℝ)^(γ/2)) ((q : ℝ)^ζ)

theorem profiles_of_round (h : OneRound) : Profiles := by
  intro γ η hg hg' he
  have hn := rounds_pos γ
  let ζ := η / (2 * (rounds γ : ℝ))
  have hz : 0 < ζ := by unfold ζ; positivity
  obtain ⟨N,hN⟩ := h γ ζ hg hg' hz
  let C := max ((2 : ℝ)^rounds γ) (N : ℝ)
  have hC : 1 ≤ C := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro q inst hq c d H K hf hh hk hm hn' hv x y
  have hqp : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  by_cases hbig : N ≤ q
  · have ht : Tile c d H K γ := ⟨hq,hf,hh,hk,hm,hn',hv⟩
    have hb := from_layers hq hg (Real.one_le_rpow hqp hz.le) (hN q hbig c d H K ht x y)
    unfold ζ at hb
    rw [exponent_cost hn] at hb
    exact hb.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hqN : (q : ℝ) ≤ N := Nat.cast_le.mpr (le_of_not_ge hbig)
    have hqC : (q : ℝ) ≤ C := hqN.trans (le_max_right _ _)
    have hu := Real.one_le_rpow hqp he.le
    exact trivial_profile (one_le_mul_of_one_le_of_one_le hC hu)
      (hv.trans ((Real.rpow_le_self_of_one_le hqp (by linarith)).trans
        (hqC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hu))))

theorem moments_of_round (h : OneRound) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) :
    TwoLists :=
  two_lists (profiles_of_round h) hp

end BoxMoments.Pairing
