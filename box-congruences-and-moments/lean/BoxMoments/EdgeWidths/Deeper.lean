module

public import BoxMoments.EdgeWidths.High

/-!
# The union of all two-deep events

A choice with all three depths equal to two is permitted. Disjoint
assignment of each collision avoids any assumption on overlaps.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts

variable {N : Powers} {D : Layout} {H : Index → ℕ} {G k q j : ℕ} [NeZero q]
  {c : Index → ZMod q} {s : Index → Finset ℤ} {z : Index → ℤ} {K : ℝ} {F : Finset Copies}

theorem split {P Q : Copies → Prop} {R T : ℝ} (w : Point → ℂ)
    (h : ∀ e ∈ F, P e ∨ Q e)
    (hl : ∀ E ⊆ F, (∀ e ∈ E, P e) → cross E w w ≤ R)
    (hr : ∀ E ⊆ F, (∀ e ∈ E, Q e) → cross E w w ≤ T) : cross F w w ≤ R + T := by
  classical
  rw [cross,← sum_filter_add_sum_filter_not F P]
  refine add_le_add (hl _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2))
    (hr _ (filter_subset _ _) ?_)
  intro e he
  exact (h e (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2

theorem Five.turn (h : Five N) : Five N.turn :=
  ⟨⟨h.1.2.2,h.1.1,h.1.2.1⟩,h.2.2.2,h.2.1,h.2.2.1⟩

theorem Five.flip (h : Five N) : Five N.flip :=
  ⟨⟨h.1.1,h.1.2.2,h.1.2.1⟩,h.2.1,h.2.2.2,h.2.2.1⟩

omit [NeZero q] in
theorem Depths.reverse {e : Copies} (h : Depths N c e j) : Depths N.turn.flip c e j :=
  ⟨fun t ht => h.1 t ⟨ht.2.2,ht.2.1,ht.1⟩,h.2.2.2,h.2.2.1,h.2.1⟩

def Deep (N : Powers) (c : Index → ZMod q) (e : Copies) := Depths N c e 1 ∨ Depths N c e 2

def TwoDeep (N : Powers) (c : Index → ZMod q) (e : Copies) :=
  Deep N c e ∨ Deep N.turn c e ∨ Deep N.turn.turn c e

theorem deep (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Five N)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hu : Uniform c s) (he : F ⊆ equalPairs (box s) (part c univ))
    (hf : ∀ e ∈ F, Deep N c e) (V : Index → ℤ → ℂ) :
    cross F (tensor V) (tensor V) ≤ 8 * (K^2 * weightMass s V) := by
  have ht (j : ℕ) (hj : j = 1 ∨ j = 2) (E : Finset Copies) (hE : E ⊆ F)
      (hp : ∀ e ∈ E, Depths N c e j) :
      cross E (tensor V) (tensor V) ≤ 4 * (K^2 * weightMass s V) := by
    rcases lt_or_gt_of_ne N.pr with hr|hr
    · exact high hm hq hb hr hh hn hv hs h hu (hE.trans he) hj hp V
    exact high hm.turn.flip (hq.trans (N.turn.flip_Q.trans N.turn_Q).symm)
      hb.turn.flip hr hh hn hv hs h hu (hE.trans he) hj (fun e hx => (hp e hx).reverse) V
  exact (split _ hf (ht 1 (Or.inl rfl)) (ht 2 (Or.inr rfl))).trans_eq (by ring)

theorem two_deep (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Five N)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hu : Uniform c s) (he : F ⊆ equalPairs (box s) (part c univ))
    (hf : ∀ e ∈ F, TwoDeep N c e) (V : Index → ℤ → ℂ) :
    cross F (tensor V) (tensor V) ≤ 24 * (K^2 * weightMass s V) := by
  have hq' := hq.trans N.turn_Q.symm
  refine (split _ hf
    (fun _ hE hp => deep hm hq hb hh hn hv hs h hu (hE.trans he) hp V)
    (fun _ hE hp => split _ hp
      (fun _ hF h' => deep hm.turn hq' hb.turn hh hn hv hs h hu (hF.trans (hE.trans he)) h' V)
      (fun _ hF h' => deep hm.turn.turn (hq'.trans N.turn.turn_Q.symm) hb.turn.turn
        hh hn hv hs h hu (hF.trans (hE.trans he)) h' V))).trans_eq ?_
  ring

end BoxMoments.EdgeWidths
