module

public import BoxMoments.Conflicts.Grid

/-!
# Moving from one signed reading to its neighbour

Changing the sign at a vertex subtracts the sum of its two signed
copies, up to an overall negation. This move has no effect on the
order at the opposite prime.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles RationalData

variable {q p a : ℕ} {D : Layout} {c : Index → ZMod q}
  {e : Copies} {s : Index → Finset ℤ}

theorem moved (c : Index → ZMod q) (e : Copies) (i : Index) (t : Reading) :
    copied (signed (sign t) c) (exchange t e) i =
      if sign t i then -copied c e i else copied c e i := by
  unfold copied
  rw [signed_value,signed_value]
  cases h : sign t i <;> simp [exchange,h]

theorem next_order (p : ℕ) (he : part c univ e.1 = part c univ e.2)
    (i : Index) (t : Reading) :
    exponent p (read c e t - copied (signed (sign t) c) (exchange t e) i) =
      columns c e p (mate i t) := by
  rw [moved]
  unfold columns
  rcases sign_cases t i with ⟨hi,ht⟩|⟨hi,ht⟩
  · rw [← difference t i hi ht,sub_sub_cancel]
  rw [← combined t i he hi ht,show read c e t - (read c e t + read c e (mate i t)) =
    -read c e (mate i t) by abel,exponent_neg]

variable [NeZero q]

theorem opposite (h : Edge D c p a) (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod q))
    (he : e ∈ equalPairs (box s) (part c univ)) (t : Reading) :
    columns c e p (mate D.k t) = columns c e p t := by
  obtain ⟨⟨hx,hy⟩,hs⟩ := mem_equalPairs.mp he
  have hu' : exponent p (copied c e D.k) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (exponent_add p _ _).trans ?_
    rw [exponent,exponent,reciprocal_order _ (hu _ hx _),reciprocal_order _ (hu _ hy _),
      max_self]
    exact h.k.le
  rw [← next_order p hs,moved,sub_eq_add_neg]
  have hm : exponent p (-(if sign t D.k then -copied c e D.k else copied c e D.k)) = 0 := by
    rw [exponent_neg]
    split <;> simp only [exponent_neg,hu']
  have hb := Triples.triangle p (read c e t)
    (-(if sign t D.k then -copied c e D.k else copied c e D.k))
  have hl := hb.1
  have hr := hb.left
  rw [hm,max_eq_left (Nat.zero_le _)] at hl hr
  exact hl.antisymm hr

theorem top_alternative (h : Edge D c p a) (ho : p ≠ 2) (hc : Uniform c s)
    (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod q))
    (he : e ∈ equalPairs (box s) (part c univ)) (t : Reading) (i : Index) (hi : i ≠ D.k) :
    columns c e p t = a ∨ columns c e p (mate i t) = a := by
  have hs : Separated (levels c p) (columns c e p) (extra p) := separated h.member hc hu he
  have hm : levels c p i = a := by
    rcases exhausted _ _ _ D.ij D.ik D.jk i with rfl|rfl|rfl
    · exact h.i
    · exact h.j
    contradiction
  have hf := hs.flip i t
  rw [hm,extra,ite_eq_right ho] at hf
  have hl := (hs.le t).trans h.high.le
  have hr := (hs.le (mate i t)).trans h.high.le
  omega

end BoxMoments.Conflicts
