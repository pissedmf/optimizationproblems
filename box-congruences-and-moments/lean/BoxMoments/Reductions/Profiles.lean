module

public import BoxMoments.Reductions.Frequencies

/-!
# Three fixed-class estimates for sums of reciprocal frequencies
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions.Grid

open Periods CubeRatios Finset Filter Patch

inductive Regime (g : Grid) (G X Y Z : ℕ) : (Triple → Prop) → Prop where
  | cubic (hc : g.Cubic) (hv : X*Y*Z*G^4 ≤ g.p*g.r*g.s) : Regime g G X Y Z g.Cancelled
  | fourth {u v : ℕ} (hc : g.Fourth u v)
      (hw : Triangle.Fourth.Chosen g.p g.r g.s u v X Y Z)
      (hv : X*Y*Z*G^4 ≤ g.p^2*u*v) : Regime g G X Y Z g.Shallow
  | fifth {u : ℕ} (hc : g.Fifth u)
      (hv : X*Y*Z*G^4 ≤ g.p*g.r*u) : Regime g G X Y Z g.UnitSides

variable {g : Grid} {q X Y Z G k d : ℕ} [NeZero q] {a b c : ZMod q} {α : ℝ}
  {E : Points} {I J K : Finset ℤ} {A : Triple → Prop}

theorem Regime.profile (h : g.Regime G X Y Z A)
    (hr : Ready G k d α) (hn : g.size ≤ G^k) (hb : g.Region E X Y Z)
    (hf : g.Fits a b c) (hu : ∀ x ∈ E, Units q x)
    (ht : ∀ x ∈ E, A (diagonal (target a b c x)))
    (he : E ⊆ I ×ˢ (J ×ˢ K)) (w v u : ℤ → ℂ) :
    profNorm E (target a b c) (pairWeight w (pairWeight v u)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J v * twoNorm K u)) := by
  have hz := hf.targets hu ht
  cases h with
  | cubic hc hv => exact hc.profile hr hn hb hv hz he w v u
  | fourth hc hw hv => exact hc.profile hr hn hb hw hv hz he w v u
  | fifth hc hv => exact hc.profile hr hn hb hv hz he w v u

end BoxMoments.Reductions.Grid
