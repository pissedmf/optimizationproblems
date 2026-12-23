module

public import BoxMoments.Cycles.Layout

/-!
# Label pairs in a chosen signed reading

The sign in the central label of the second input accounts for the
parallel cancellation. Both outer matches identify labels across copies.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset Pairing Triples Adelic Reductions

abbrev Labels (g : Grid) := ZMod g.P × ZMod g.S × ZMod g.R

namespace Layout

variable (D : Layout) (g : Grid) {q : ℕ} (c : Index → ZMod q)

def fst (x : ℤ) := (red g.P (reciprocal (c D.i) x),red g.S (reciprocal (c D.i) x))
def snd (x : ℤ) := (-red g.P (reciprocal (c D.j) x),red g.R (reciprocal (c D.j) x))
def last (x : ℤ) := (red g.S (reciprocal (c D.k) x),red g.R (reciprocal (c D.k) x))

def label (x : Point) : Labels g :=
  ((D.fst g c (x D.i)).1,(D.fst g c (x D.i)).2,(D.snd g c (x D.j)).2)

def central (x : Point) := (D.fst g c (x D.i)).1 = (D.snd g c (x D.j)).1
def crossed (x y : Point) := D.last g c (y D.k) = (D.label g c x).2

def targetTest (A : Periods.Triple → Prop) (x : Point) := A (Grid.diagonal (part c univ x))

structure Matched (A : Periods.Triple → Prop) (e : Copies) : Prop where
  first : D.central g c e.1
  second : D.central g c e.2
  across : D.crossed g c e.1 e.2
  back : D.crossed g c e.2 e.1
  test : targetTest c A e.1

def pieces (s : Index → Finset ℤ) (A : Periods.Triple → Prop) (l m : Labels g) : Finset Point := by
  classical
  exact (box s).filter (fun x => targetTest c A x ∧ D.fst g c (x D.i) = (l.1,l.2.1) ∧
    D.snd g c (x D.j) = (l.1,l.2.2) ∧ D.last g c (x D.k) = m.2)

variable {D g c} {s : Index → Finset ℤ} {A : Periods.Triple → Prop} {l m : Labels g}
  {x y : Point} {e : Copies}

theorem mem_piece : x ∈ D.pieces g c s A l m ↔ x ∈ box s ∧
    targetTest c A x ∧ D.fst g c (x D.i) = (l.1,l.2.1) ∧
    D.snd g c (x D.j) = (l.1,l.2.2) ∧ D.last g c (x D.k) = m.2 := by
  classical
  exact mem_filter

theorem compatible (hx : x ∈ box s) (ht : targetTest c A x) (hc : D.central g c x)
    (hm : D.crossed g c y x) : x ∈ D.pieces g c s A (D.label g c x) (D.label g c y) :=
  mem_piece.mpr ⟨hx,ht,rfl,Prod.ext hc.symm rfl,hm⟩

theorem Matched.in_pieces (h : D.Matched g c A e) (he : e ∈ equalPairs (box s) (part c univ)) :
    e.1 ∈ D.pieces g c s A (D.label g c e.1) (D.label g c e.2) ∧
    e.2 ∈ D.pieces g c s A (D.label g c e.2) (D.label g c e.1) ∧
    part c univ e.1 = part c univ e.2 := by
  obtain ⟨⟨hx,hy⟩,heq⟩ := mem_equalPairs.mp he
  refine ⟨compatible hx h.test h.first h.back,compatible hy ?_ h.second h.across,heq⟩
  unfold targetTest
  rw [← heq]
  exact h.test

end Layout

end BoxMoments.Cycles
