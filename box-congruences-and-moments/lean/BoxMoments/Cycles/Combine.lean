module

public import BoxMoments.Cycles.Estimate

/-!
# Recombination of the six lists

Any subset of the matched collision event is allowed. Extra restrictions
can be dropped once the absolute values are in place.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles.Layout

open Finset Triples Adelic Reductions Periods

variable {D : Layout} {g : Grid} {q G k : ℕ} [NeZero q] {c : Index → ZMod q}
  {s : Index → Finset ℤ} {F : Finset Copies} {H : Index → ℕ} {u : Index → ℤ}
  {K : ℝ} {A : Triple → Prop}

theorem combine (ha : D.Allowed g H G A) (hh : Supply G k H K)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hf : D.Live g c) (hn : g.size ≤ G^k)
    (he : F ⊆ equalPairs (box s) (part c univ)) (hm : ∀ e ∈ F, D.Matched g c A e)
    (w : Index → ℤ → ℂ) :
    cross F (tensor w) (tensor w) ≤ K^2 * weightMass s w := by
  rw [weightMass,D.prod]
  let : NeZero g.P := ⟨g.core.positive.ne'⟩
  let : NeZero g.R := ⟨g.right.positive.ne'⟩
  let : NeZero g.S := ⟨g.left.positive.ne'⟩
  refine two_triangles (pieces := D.pieces g c s A) (l := D.label g c)
    (z := part c univ) (f := D.fst g c) (g := D.snd g c) (h := D.last g c)
    (fun e hx => (hm e hx).in_pieces (he hx)) ?_
  intro l m
  let I := fibre (s D.i) (D.fst g c) (l.1,l.2.1)
  let J := fibre (s D.j) (D.snd g c) (l.1,l.2.2)
  let L := fibre (s D.k) (D.last g c) m.2
  let V : Index → Finset ℤ := fun a => if a = D.i then I else if a = D.j then J else L
  have hi : V D.i = I := ite_eq_left rfl
  have hj : V D.j = J := by simp [V,D.ij.symm]
  have hl : V D.k = L := by simp [V,D.ik.symm,D.jk.symm]
  have hu : ∀ a, V a ⊆ units q (u a) (H a) := by
    intro a
    rcases exhausted _ _ _ D.ij D.ik D.jk a with rfl|rfl|rfl
    · rw [hi]; exact (filter_subset _ _).trans (hs _)
    · rw [hj]; exact (filter_subset _ _).trans (hs _)
    rw [hl]; exact (filter_subset _ _).trans (hs _)
  have ht : D.pieces g c s A l m ⊆ box V := by
    intro x hx
    obtain ⟨hx,_,h₁,h₂,h₃⟩ := mem_piece.mp hx
    apply mem_box.mpr
    intro a
    rcases exhausted _ _ _ D.ij D.ik D.jk a with rfl|rfl|rfl
    · rw [hi]; exact mem_filter.mpr ⟨mem_box.mp hx _,h₁⟩
    · rw [hj]; exact mem_filter.mpr ⟨mem_box.mp hx _,h₂⟩
    rw [hl]; exact mem_filter.mpr ⟨mem_box.mp hx _,h₃⟩
  have hp := estimate ha hh hu h hf.fits hn (hf.classes (on_units hs)) ht
    (fun _ hx => (mem_piece.mp hx).2.1) w
  rw [D.norm_mass,hi,hj,hl,← mul_assoc (twoNorm _ _)] at hp
  exact hp

end BoxMoments.Cycles.Layout
