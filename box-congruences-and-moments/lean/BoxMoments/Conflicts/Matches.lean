module

public import BoxMoments.Conflicts.Price

/-!
# Cancellation gives parallel and crossed equalities of reciprocal labels
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles RationalData Pairing

variable {q p a n : ℕ} [NeZero q] {D : Layout} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ}

theorem Edge.projection (h : Edge D c p a) (hn : n ≤ a)
    {x : Point} (hu : ∀ i, IsUnit (x i:ZMod q)) :
    red (p^n) (part c univ x) =
      red (p^n) (reciprocal (c D.i) (x D.i)) + red (p^n) (reciprocal (c D.j) (x D.j)) := by
  have hd := (h.prime.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr (hn.trans h.total.ge)
  have hz : red (p^n) (reciprocal (c D.k) (x D.k)) = 0 := by
    have ho : exponent p (reciprocal (c D.k) (x D.k)) = 0 := by
      rw [exponent,reciprocal_order _ (hu _)]
      exact h.k
    exact vanish h.prime h.total (by rwa [ho,Nat.sub_zero])
  rw [D.total,Reductions.Grid.target]
  change red (p^n) (reciprocal (c D.i) (x D.i) + reciprocal (c D.j) (x D.j) +
    reciprocal (c D.k) (x D.k)) = _
  simp only [red_eq hd,map_add] at hz ⊢
  rw [hz,add_zero]

theorem Edge.parallel (h : Edge D c p a) (hn : n ≤ a)
    {x : Point} (hu : ∀ i, IsUnit (x i:ZMod q))
    (ht : red (p^n) (part c univ x) = 0) :
    red (p^n) (reciprocal (c D.i) (x D.i)) = -red (p^n) (reciprocal (c D.j) (x D.j)) :=
  eq_neg_of_add_eq_zero_left ((h.projection hn hu).symm.trans ht)

theorem Edge.transverse (h : Edge D c p a) (hn : n ≤ a)
    (hx : ∀ i, IsUnit (e.1 i:ZMod q)) (hy : ∀ i, IsUnit (e.2 i:ZMod q))
    (he : part c univ e.1 = part c univ e.2)
    (ht : red (p^n) (part c univ e.1 - copied c e D.i) = 0) :
    red (p^n) (reciprocal (c D.j) (e.2 D.j)) = red (p^n) (reciprocal (c D.i) (e.1 D.i)) ∧
    red (p^n) (reciprocal (c D.j) (e.1 D.j)) = red (p^n) (reciprocal (c D.i) (e.2 D.i)) := by
  have hd := (h.prime.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr (hn.trans h.total.ge)
  have ha := h.projection hn hx
  have hb := h.projection hn hy
  rw [← he] at hb
  simp only [copied,red_eq hd,map_sub,map_add,sub_eq_zero] at ha hb ht ⊢
  constructor
  · rw [add_comm] at ht
    exact add_left_cancel (hb.symm.trans ht)
  exact add_left_cancel (ha.symm.trans ht)

end BoxMoments.Conflicts
