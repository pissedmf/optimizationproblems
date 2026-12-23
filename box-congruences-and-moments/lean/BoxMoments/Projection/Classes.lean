module

public import BoxMoments.Projection.Marked
public import BoxMoments.EdgeWidths.Rounding

/-!
# Projection on an actual class of the three reciprocal lists
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Projection

open Periods Reductions Triples Adelic Cycles Patch EdgeWidths

def widths (D : Layout) (g : Grid) (H : Index → ℕ) : Size :=
  ⟨rounded (H D.i) g.DX,rounded (H D.j) g.DY,rounded (H D.k) g.DZ,
    Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _⟩

def Fixed (E : Finset Point) := ∃ i, ∀ x ∈ E, ∀ y ∈ E, x i = y i

def Reduced (D : Layout) (g : Grid) (H : Index → ℕ) (t : Triple) (E : Finset Point)
    (G d : ℕ) (α β : ℝ) :=
  ∃ x ∈ E, ∃ h : g.At t (D.tuple x),
    (orient h.triangle).Outcome (widths D g H)
      ((E.image D.tuple).image (g.translate (D.tuple x))) G d α β

variable {D : Layout} {g : Grid} {q G k d : ℕ} [NeZero q] {c : Index → ZMod q}
  {s : Index → Finset ℤ} {H : Index → ℕ} {z : Index → ℤ}
  {E : Finset Point} {α β : ℝ} {w : ZMod q}

theorem on_class (hr : Ready G k 3 d (α/2) β) (hg : 3 ≤ G)
    (hl : D.Live g c) (hw : EdgeWidths.Capacity D g H) (hn : g.size ≤ G^k)
    (hv : 8 * size H univ * G^4 ≤ g.DX*g.DY*g.DZ*(base g)^3)
    (hm : Marked g (Grid.diagonal w)) (hh : ∀ i, 0 < H i)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (he : E ⊆ box s)
    (hc : g.Classes (E.image D.tuple)) (ht : ∀ x ∈ E, part c univ x = w)
    (ha : (G:ℝ)^α ≤ E.card) :
    Fixed E ∨ Reduced D g H (Grid.diagonal w) E G d α β := by
  by_cases hb : D.Narrow g H
  · exact .inl (hb.fixed hs he hc)
  right
  have hG : 0 < G := by omega
  have hE : 0 < E.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ha)
  obtain ⟨x,hx⟩ := card_pos.mp hE
  have at_all (y : Point) (hy : y ∈ E) : g.At (Grid.diagonal w) (D.tuple y) := by
    have hu (i : Index) : IsUnit (y i:ZMod q) := (mem_units.mp (hs i (mem_box.mp (he hy) i))).2
    rw [← ht y hy,D.total]
    exact hl.fits.diagonal ⟨hu _,hu _,hu _⟩
  have h := at_all x hx
  refine ⟨x,hx,h,?_⟩
  have hR := (hw.widths hh).region hh hs he hc
  have hi := mem_image_of_mem D.tuple hx
  have ht' := h.sites hR hi (by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact at_all a ha)
  have hn' : (orient h.triangle).N ≤ G^k := by
    change g.M*g.N*g.L ≤ G^k
    rw [mul_right_comm]
    exact hn
  apply System.extract hr hG hn' (hm.reduced (S := widths D g H) h hg (product hb hv)) ht'.box (orient_on ht'.solves)
  rwa [card_image_of_injOn (hc.inj hi),card_image_of_injective _ D.injective]

end BoxMoments.Projection
