module

public import BoxMoments.EdgeWidths.Choice

/-!
# Volume comparisons for all four reduced systems

Each pair of incident step sizes is charged in the product of the
three widths. The residual factors are those in the strict estimates.
-/

@[expose] public section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts

variable {g : Grid} {B : Layout} {H : Index → ℕ} {G u v : ℕ}

theorem cubes (h : g.Cubic) :
    g.DX*g.DY*g.DZ*(g.p*g.r*g.s) = g.p^3*g.s^3*g.r^3 := by
  rw [Grid.DX,Grid.DY,Grid.DZ,h.p,h.s,h.r]
  ring

theorem fourth (h : g.Fourth u v) :
    g.DX*g.DY*g.DZ*(g.p^2*u*v) = g.p^4*(g.s^2*u)*(g.r^2*v) := by
  rw [Grid.DX,Grid.DY,Grid.DZ,h.p,h.s,h.r]
  ring

theorem fifth (h : g.Fifth u) :
    g.DX*g.DY*g.DZ*(g.p*g.r*u) = g.p^5*g.s^5*g.r^5 := by
  rw [Grid.DX,Grid.DY,Grid.DZ,h.p,h.r]
  rcases h.side with ⟨hs,_,rfl⟩|⟨hs,_,rfl⟩ <;> rw [hs] <;> ring

theorem cube_tile (h : g.Cubic) (hc : Capacity B g H) (hh : ∀ i, 0 < H i)
    (hv : 8 * size H univ * G^4 ≤ g.p^3*g.s^3*g.r^3) :
    B.Allowed g H G g.Cancelled := by
  by_cases hn : B.Narrow g H
  · exact Or.inl hn
  rw [← cubes h] at hv
  exact Or.inr ⟨_,_,_,hc.widths hh,Grid.Regime.cubic h (product hn hv)⟩

theorem fourth_tile (h : g.Fourth u v) (hc : Capacity B g H) (hh : ∀ i, 0 < H i)
    (hv : 8 * size H univ * G^4 ≤ g.p^4*(g.s^2*u)*(g.r^2*v))
    (hs : H B.k ≤ (g.s*g.r)^2 ∨ (v = g.r ∧ H B.i ≤ (g.p*g.s)^2) ∨
      (u = g.s ∧ H B.j ≤ (g.p*g.r)^2)) :
    B.Allowed g H G g.Shallow := by
  by_cases hn : B.Narrow g H
  · exact Or.inl hn
  rw [← fourth h] at hv
  refine Or.inr ⟨_,_,_,hc.widths hh,Grid.Regime.fourth h ?_ (product hn hv)⟩
  rcases hs with hz|⟨he,hx⟩|⟨he,hy⟩
  · exact Or.inl (cap g.dz (hh _) (by rw [Grid.DZ,h.s,h.r,mul_comm g.r g.s,← sq]; exact hz))
  · exact Or.inr (Or.inl ⟨he,cap g.dx (hh _) (by rw [Grid.DX,h.p,h.s,← sq]; exact hx)⟩)
  exact Or.inr (Or.inr ⟨he,cap g.dy (hh _) (by rw [Grid.DY,h.p,h.r,← sq]; exact hy)⟩)

theorem fifth_tile (h : g.Fifth u) (hc : Capacity B g H) (hh : ∀ i, 0 < H i)
    (hv : 8 * size H univ * G^4 ≤ g.p^5*g.s^5*g.r^5) :
    B.Allowed g H G g.UnitSides := by
  by_cases hn : B.Narrow g H
  · exact Or.inl hn
  rw [← fifth h] at hv
  exact Or.inr ⟨_,_,_,hc.widths hh,Grid.Regime.fifth h (product hn hv)⟩

end BoxMoments.EdgeWidths
