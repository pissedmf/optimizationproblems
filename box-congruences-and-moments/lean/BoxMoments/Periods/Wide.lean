module

public import BoxMoments.Periods.Swap

/-!
# The wide triangle extraction theorem

A large third-coordinate fibre is the only alternative to a
polynomial piece. The exponent and degree are uniform in the
frame, the chosen equations, the widths and the set of solutions.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch Filter

def WideExtraction (G k d : ℕ) (α θ δ : ℝ) :=
  ∀ {S : Frame} {J : Frame.System S} {X Y Z : ℕ} {E : Points},
    S.N ≤ G^k → S.Wide X Y Z (G^2) → Box E X Y Z → J.On E →
    (G:ℝ)^α ≤ E.card → FibreBound E three ((G:ℝ)^θ) →
    ∃ W : Piece J.core J.left J.right E d, (G:ℝ)^δ ≤ W.nodes.card

theorem wide (h : ∀ d, IntegralSupply d) {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) :
    ∃ (D : ℕ) (θ δ : ℝ), 1 ≤ D ∧ 0 < θ ∧ 0 < δ ∧
      ∀ᶠ G in atTop, WideExtraction G k D α θ δ := by
  obtain ⟨d,β,hd,hβ,h₁⟩ := ready (h 3) hk (half_pos ha)
  obtain ⟨n,δ,hn,hδ,h₂⟩ := ready (h (4+2*d)) hk (half_pos hβ)
  let θ := min (α/2) (β/2)
  have hθ : θ ≤ α/2 := min_le_left _ _
  have hb : θ < β := (min_le_right _ _).trans_lt (half_lt_self hβ)
  refine ⟨d*n,θ,δ,Nat.mul_pos hd hn,lt_min (half_pos ha) (half_pos hβ),hδ,?_⟩
  filter_upwards [h₁,h₂,card_threshold hβ d,lower_exponent (half_lt_self hβ) 2,
    eventually_ge_atTop (3*(d+1))] with G hr hs ht hu hg
  intro S J X Y Z E hm hw he hj hc hf
  rcases hw.orient with ⟨D,route⟩ | ⟨D,route⟩
  · exact route.passage hr hs hd hg hm ht hu hθ hb hw.x hw.y hw.z he hj hc hf
  have hm' : S.swap.N ≤ G^k := (S.swap_N).trans_le hm
  have hc' : (G:ℝ)^α ≤ (E.image exchange).card := by rw [exchange_size]; exact hc
  obtain ⟨R,hR⟩ := route.passage hr hs hd hg hm' ht hu hθ hb hw.y hw.x hw.z
    he.exchange (J.on_swap hj) hc' (hf.image exchange (fun _ _ => rfl))
  exact ⟨Piece.reverse (e := J.core) R,hR⟩

end BoxMoments.Periods
