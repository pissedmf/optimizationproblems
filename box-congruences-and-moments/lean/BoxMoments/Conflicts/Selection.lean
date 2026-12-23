module

public import BoxMoments.Conflicts.Mate

/-!
# Selecting the position of the cancellation

Make the two outer targets units in succession. Each move uses
a vertex opposite the other edge and hence preserves its order.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles

variable {q p a : ℕ} [NeZero q] {D : Layout} {N : Powers} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ}

structure Collision (s : Index → Finset ℤ) (c : Index → ZMod q) (e : Copies) : Prop where
  colour : Uniform c s
  units : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod q)
  mem : e ∈ equalPairs (box s) (part c univ)

theorem Collision.flip (h : Collision s c e) (he : Edge D c p a)
    (ho : p ≠ 2) (t : Reading) {i : Index} (hi : i ≠ D.k) :
    columns c e p t = a ∨ columns c e p (mate i t) = a :=
  top_alternative he ho h.colour h.units h.mem t i hi

theorem Collision.unique (h : Collision s c e) (he : Edge D c p a)
    (ho : p ≠ 2) {t v : Reading} (ht : columns c e p t ≠ a) (hv : columns c e p v ≠ a) :
    columns c e p t = columns c e p v := by
  by_cases hh : t = v
  · rw [hh]
  obtain ⟨i,hi⟩ := mate_exists t v hh
  subst v
  by_cases hi : i = D.k
  · subst i
    exact (opposite he h.units h.mem t).symm
  exact False.elim (hv ((h.flip he ho t hi).resolve_left ht))

theorem Collision.select (h : Collision s c e) (hm : N.Orders D (indices c)) (hq : q = N.Q)
    (hs : N.s ≠ 2) (hr : N.r ≠ 2) :
    ∃ t, columns c e N.s t = N.b ∧ columns c e N.r t = N.d := by
  have hl := hm.left hq
  have hu := hm.right hq
  obtain ⟨t,ht⟩ : ∃ t, columns c e N.s t = N.b := by
    rcases h.flip hl hs 0 (i := D.i) D.ij with ht|ht
    · exact ⟨_,ht⟩
    exact ⟨_,ht⟩
  rcases h.flip hu hr t (i := D.j) D.ij.symm with hv|hv
  · exact ⟨_,ht,hv⟩
  exact ⟨_,(opposite hl h.units h.mem t).trans ht,hv⟩

def Conflict (N : Powers) (c : Index → ZMod q) (e : Copies) :=
  ∀ t, ¬(columns c e N.p t = N.a ∧ columns c e N.s t = N.b ∧ columns c e N.r t = N.d)

structure Selected (N : Powers) (D : Layout) (c : Index → ZMod q) (e : Copies)
    (u v w : ℕ) (t : Reading) : Prop where
  left : columns c e N.s t = N.b
  right : columns c e N.r t = N.d
  central : N.a - columns c e N.p t = u
  acrossI : N.b - columns c e N.s (mate D.i t) = v
  acrossJ : N.d - columns c e N.r (mate D.j t) = w

def HasDepth (c : Index → ZMod q) (e : Copies) (p a h : ℕ) :=
  ∃ t, a - columns c e p t = h

theorem Collision.force (h : Collision s c e) (he : Edge D c p a)
    (ho : p ≠ 2) {t : Reading} {n : ℕ} (hn : 0 < n) (hd : HasDepth c e p a n)
    (ht : columns c e p t ≠ a) : a - columns c e p t = n := by
  obtain ⟨v,hv⟩ := hd
  rw [h.unique he ho ht (show columns c e p v ≠ a by omega),hv]

theorem Collision.forced (h : Collision s c e) (hm : N.Orders D (indices c))
    (hq : q = N.Q) (ho : N.Odd) (hc : Conflict N c e)
    {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hp : HasDepth c e N.p N.a u) (hs : HasDepth c e N.s N.b v) (hr : HasDepth c e N.r N.d w) :
    ∃ t, Selected N D c e u v w t := by
  obtain ⟨t,hl,hr'⟩ := h.select hm hq ho.2.1 ho.2.2
  have ht : columns c e N.p t ≠ N.a := fun hh => hc t ⟨hh,hl,hr'⟩
  refine ⟨t,hl,hr',h.force (hm.edge hq) ho.1 hu hp ht,
    h.force (hm.left hq) ho.2.1 hv hs ?_,h.force (hm.right hq) ho.2.2 hw hr ?_⟩
  · intro hu'
    exact hc _ ⟨(h.flip (hm.edge hq) ho.1 t D.ik).resolve_left ht,hu',
      (opposite (hm.right hq) h.units h.mem t).trans hr'⟩
  intro hu'
  exact hc _ ⟨(h.flip (hm.edge hq) ho.1 t D.jk).resolve_left ht,
    (opposite (hm.left hq) h.units h.mem t).trans hl,hu'⟩

end BoxMoments.Conflicts
