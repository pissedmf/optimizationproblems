module

public import BoxMoments.Conflicts.Selection

/-!
# The fourth reading of a conflict

Start with a reading having cancellation on the central edge alone.
Moving at the opposite vertex preserves that cancellation and switches
both other edges to the remaining allowed depths.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Finset Triples Adelic Cycles Conflicts

theorem mates : ∀ (i j k : Index) (t : Reading), i ≠ j → i ≠ k → j ≠ k →
    mate i (mate k t) = mate j t ∧ mate j (mate k t) = mate i t := by decide

variable {q : ℕ} [NeZero q] {D : Layout} {N : Powers} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ}

theorem all_three (h : Collision s c e) (hm : N.Orders D (indices c))
    (hq : q = N.Q) (ho : N.Odd) (hc : Conflict N c e)
    {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hp : HasDepth c e N.p N.a u) (hs : HasDepth c e N.s N.b v)
    (hr : HasDepth c e N.r N.d w) :
    ∃ t : Reading, N.a - columns c e N.p t = u ∧
      N.b - columns c e N.s t = v ∧ N.d - columns c e N.r t = w := by
  obtain ⟨t,ht⟩ := h.forced hm hq ho hc hu hv hw hp hs hr
  obtain ⟨hi,hj⟩ := mates _ _ _ t D.ij D.ik D.jk
  refine ⟨mate D.k t,?_,?_,?_⟩
  · rw [opposite (hm.edge hq) h.units h.mem]
    exact ht.central
  · have he := opposite (hm.left hq) h.units h.mem (mate D.k t)
    change columns c e N.s (mate D.j (mate D.k t)) = _ at he
    rw [← he,hj]
    exact ht.acrossI
  have he := opposite (hm.right hq) h.units h.mem (mate D.k t)
  change columns c e N.r (mate D.i (mate D.k t)) = _ at he
  rw [← he,hi]
  exact ht.acrossJ

theorem fourth (h : Collision s c e) (hm : N.Orders D (indices c))
    (hq : q = N.Q) (ho : N.Odd) (hc : Conflict N c e)
    {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hp : HasDepth c e N.p N.a u) (hs : HasDepth c e N.s N.b v)
    (hr : HasDepth c e N.r N.d w) :
    ∃ t, N.p ∣ (Triples.read c e t).val ∧ N.s ∣ (Triples.read c e t).val ∧
      N.r ∣ (Triples.read c e t).val := by
  obtain ⟨t,ht,hl,hr⟩ := all_three h hm hq ho hc hu hv hw hp hs hr
  have aux {p a b : ℕ} (hh : p.Prime) (he : q.factorization p = a)
      (h₁ : 0 < b) (h₂ : a - columns c e p t = b) :
      p ∣ (Triples.read c e t).val := by
    simpa only [pow_one] using Conflicts.divides (z := Triples.read c e t) hh he
      (show 1 ≤ _ from h₂.symm ▸ h₁)
  exact ⟨t,aux N.hp (hm.edge hq).total hu ht,aux N.hs (hm.left hq).total hv hl,
    aux N.hr (hm.right hq).total hw hr⟩

end BoxMoments.Projection
