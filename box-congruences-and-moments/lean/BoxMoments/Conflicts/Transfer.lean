module

public import BoxMoments.Conflicts.Matches

/-!
# From a selected sign pattern to the six-copy estimate

The witnesses used to choose a reading can differ across collisions.
Once the reading is fixed all collisions use the same three grids.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles RationalData Pairing Reductions

variable {q : ℕ} [NeZero q] {D : Layout} {N : Powers} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ} {t : Reading}

theorem Selected.matched (hm : N.Orders D (indices c)) (hq : q = N.Q)
    (ho : N.Odd) (u : Mark N.a) (v : Mark N.b) (w : Mark N.d)
    {A : Periods.Triple → Prop} (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod q))
    (hc : e ∈ equalPairs (box s) (part c univ)) (h : Selected N D c e u.val v.val w.val t)
    (ht : A (Grid.diagonal (read c e t))) :
    D.Matched ((hm.signed t).grid hq ho u v w) (signed (sign t) c) A (exchange t e) := by
  have he := (mem_equalPairs.mp hc).2
  obtain ⟨⟨hx,hy⟩,hh⟩ := mem_equalPairs.mp (exchange_collision t hc)
  have hp := (hm.signed t).edge hq
  have hl := (hm.signed t).left hq
  have hr := (hm.signed t).right hq
  have hm₁ : u.val ≤ N.a := by have := u.half; omega
  have hm₂ : v.val ≤ N.b := by have := v.half; omega
  have hm₃ : w.val ≤ N.d := by have := w.half; omega
  have hz : red (N.p^u.val) (part (signed (sign t) c) univ (exchange t e).1) = 0 :=
    vanish N.hp hp.total h.central.ge
  have hs := hl.transverse hm₂ (hu _ hx) (hu _ hy) hh
    (vanish N.hs hl.total (by
      change v.val ≤ N.b - exponent N.s (read c e t - copied _ _ D.i)
      rw [next_order N.s he]
      exact h.acrossI.ge))
  have ht' := hr.transverse hm₃ (hu _ hx) (hu _ hy) hh
    (vanish N.hr hr.total (by
      change w.val ≤ N.d - exponent N.r (read c e t - copied _ _ D.j)
      rw [next_order N.r he]
      exact h.acrossJ.ge))
  exact ⟨hp.parallel hm₁ (hu _ hx) hz,hp.parallel hm₁ (hu _ hy) (by rwa [← hh]),
    Prod.ext hs.1 ht'.1,Prod.ext hs.2 ht'.2,ht⟩

theorem Selected.unitSides (hm : N.Orders D (indices c)) (hq : q = N.Q)
    {a b d : ℕ} (h : Selected N D c e a b d t) {g : Grid} (hs : g.s = N.s) (hr : g.r = N.r) :
    g.UnitSides (Grid.diagonal (read c e t)) := by
  rw [Grid.UnitSides,hs,hr]
  exact ⟨digit_unit N.hs N.hb (hm.left hq).total h.left,
    digit_unit N.hr N.hd (hm.right hq).total h.right⟩

theorem Selected.cancelled (hm : N.Orders D (indices c)) (hq : q = N.Q)
    {a b d : ℕ} (ha : 0 < a) (h : Selected N D c e a b d t)
    {g : Grid} (hp : g.p = N.p) (hs : g.s = N.s) (hr : g.r = N.r) :
    g.Cancelled (Grid.diagonal (read c e t)) := by
  refine ⟨?_,h.unitSides hm hq hs hr⟩
  rw [hp]
  apply Int.ofNat_dvd.mpr
  have hh : 1 ≤ N.a - exponent N.p (read c e t) := ha.trans_le h.central.ge
  simpa only [pow_one] using divides N.hp (hm.edge hq).total hh

theorem Selected.shallow (hm : N.Orders D (indices c)) (hq : q = N.Q)
    {b d : ℕ} (ha : 2 ≤ N.a) (h : Selected N D c e 1 b d t)
    {g : Grid} (hp : g.p = N.p) (hs : g.s = N.s) (hr : g.r = N.r) :
    g.Shallow (Grid.diagonal (read c e t)) := by
  refine ⟨?_,h.unitSides hm hq hs hr⟩
  rw [hp]
  exact digit_one N.hp ha (hm.edge hq).total h.central

end BoxMoments.Conflicts
