module

public import BoxMoments.Cycles.Steps
public import BoxMoments.Cycles.Fixed

/-!
# Passing from the three input intervals to the reduced region

For each layout, one short interval suffices for a singleton. In the
other case an upper bound on each rounded width gives the region.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles.Layout

open Finset Triples Adelic Reductions Periods Patch

def Narrow (D : Layout) (g : Grid) (H : Index → ℕ) :=
  H D.i ≤ g.DX ∨ H D.j ≤ g.DY ∨ H D.k ≤ g.DZ

structure Widths (D : Layout) (g : Grid) (H : Index → ℕ) (X Y Z : ℕ) : Prop where
  coverX : H D.i ≤ g.DX*X
  coverY : H D.j ≤ g.DY*Y
  coverZ : H D.k ≤ g.DZ*Z
  capX : X ≤ g.M*g.L
  capY : Y ≤ g.M*g.N
  capZ : Z ≤ g.L*g.N

def Allowed (D : Layout) (g : Grid) (H : Index → ℕ) (G : ℕ) (A : Triple → Prop) :=
  D.Narrow g H ∨ ∃ X Y Z, D.Widths g H X Y Z ∧ g.Regime G X Y Z A

variable {D : Layout} {g : Grid} {q G X Y Z : ℕ}
  {s : Index → Finset ℤ} {E : Finset Point} {H : Index → ℕ} {u : Index → ℤ}

theorem Narrow.fixed (h : D.Narrow g H) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (he : E ⊆ box s) (hc : g.Classes (E.image D.tuple)) :
    ∃ k, ∀ x ∈ E, ∀ y ∈ E, x k = y k := by
  have hm (x : Point) (hx : x ∈ E) (i : Index) := (mem_units.mp (hs i (mem_box.mp (he hx) i))).1
  rcases h with h|h|h
  · exact ⟨D.i,fun x hx y hy => Pairing.interval_eq h (hm _ hx _) (hm _ hy _)
      (hc.first _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hx))⟩
  · exact ⟨D.j,fun x hx y hy => Pairing.interval_eq h (hm _ hx _) (hm _ hy _)
      (hc.second _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hx))⟩
  exact ⟨D.k,fun x hx y hy => Pairing.interval_eq h (hm _ hx _) (hm _ hy _)
    (hc.third _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hx))⟩

theorem Widths.region (h : D.Widths g H X Y Z) (hh : ∀ i, 0 < H i)
    (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (he : E ⊆ box s) (hc : g.Classes (E.image D.tuple)) :
    g.Region (E.image D.tuple) X Y Z := by
  have hm (i : Index) (n : ℕ) (hn : H i ≤ n) (f : Triple → ℤ)
      (hf : ∀ x, f (D.tuple x) = x i) : Spread (E.image D.tuple) f n := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have ha := mem_interval.mp (mem_units.mp (hs i (mem_box.mp (he hv) i))).1
    have hb := mem_interval.mp (mem_units.mp (hs i (mem_box.mp (he hw) i))).1
    rw [hf,hf]
    omega
  exact ⟨hc,⟨hm _ _ h.coverX _ (fun _ => rfl),hm _ _ h.coverY _ (fun _ => rfl),
    hm _ _ h.coverZ _ (fun _ => rfl)⟩,(Nat.pos_of_mul_pos_left ((hh _).trans_le h.coverX)),
    (Nat.pos_of_mul_pos_left ((hh _).trans_le h.coverY)),
    (Nat.pos_of_mul_pos_left ((hh _).trans_le h.coverZ)),h.capX,h.capY,h.capZ⟩

end BoxMoments.Cycles.Layout
