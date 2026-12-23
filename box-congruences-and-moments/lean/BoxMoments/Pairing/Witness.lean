module

public import BoxMoments.Pairing.Problem

/-!
# Certificates at individual points of a fibre

The parameter zero singles out the point. The two coordinate polynomials
both vary, because each individual phase is injective on the short interval.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Pairing

open Patch

variable {q a b h H K D A : ℕ} {x y : ℤ} {γ : ℝ} {c d u : ZMod q}
  {s t : Finset ℤ} {E F : Points} {e : ℤ × ℤ}

def centred (P : ℤ[X]) := P - C (P.eval 0)

/-- A witness carries the polynomial identity and the coefficient bounds
at a point. The congruences are also recorded for the centred polynomials. -/
structure Witness (c d : ZMod q) (H K h D A : ℕ) (e : ℤ × ℤ) where
  P : ℤ[X]
  Q : ℤ[X]
  base : param P Q 0 = e
  first : Small (centred P) D (A*H)
  second : Small (centred Q) D (A*K)
  varies : 0 < (centred P).natDegree ∧ 0 < (centred Q).natDegree
  main : identityMod q (curve c d (phase c d e)) P Q
  left : ∀ i, (h : ℤ) ∣ (centred P).coeff i
  right : ∀ i, (h : ℤ) ∣ (centred Q).coeff i

theorem centred_test {P : ℤ[X]} {z : ℤ}
    (ht : ∀ i, (h : ℤ) ∣ (P - (z : ℤ[X])).coeff i) :
    ∀ i, (h : ℤ) ∣ (centred P).coeff i := by
  intro i
  cases i with
  | zero => simp [centred,coeff_zero_eq_eval_zero]
  | succ i =>
    have he : (z : ℤ[X]) = C z := by simp
    simpa only [centred,he,coeff_sub,coeff_C,Nat.succ_ne_zero,ite_false] using ht (i+1)

theorem centred_varies {P : ℤ[X]} {z w : ℤ} (he : P.eval z ≠ P.eval w) :
    0 < (centred P).natDegree := by
  by_contra! h
  have hc := eq_C_of_natDegree_le_zero h
  have hu := congrArg (eval z) hc
  have hv := congrArg (eval w) hc
  simp only [centred,eval_sub,eval_C] at hu hv
  exact he (sub_left_inj.mp (hu.trans hv.symm))

theorem reciprocal_injective (hm : H ≤ addOrderOf c) {z w : ℤ}
    (hz : z ∈ units q x H) (hw : w ∈ units q x H) (he : reciprocal c z = reciprocal c w) :
    z = w :=
  interval_eq hm (mem_units.mp hz).1 (mem_units.mp hw).1
    ((reciprocal_eq_iff _ (mem_units.mp hz).2 (mem_units.mp hw).2).mp he)

theorem distinct_coordinates (ht : Tile c d H K γ)
    (st : State (units q x H) (units q y K) c d a b h s t E)
    {z w : ℤ × ℤ} (hz : z ∈ fibre E (phase c d) u) (hw : w ∈ fibre E (phase c d) u)
    (hne : z ≠ w) : z.1 ≠ w.1 ∧ z.2 ≠ w.2 := by
  have he := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  unfold phase target at he
  have hi := state_inputs st (mem_filter.mp hz).1
  have hj := state_inputs st (mem_filter.mp hw).1
  constructor
  · intro hx
    rw [hx] at he
    exact hne (Prod.ext hx (reciprocal_injective ht.right hi.2 hj.2 (add_left_cancel he)))
  · intro hy
    rw [hy] at he
    exact hne (Prod.ext (reciprocal_injective ht.left hi.1 hj.1 (add_right_cancel he)) hy)

variable [NeZero q]

theorem witnessed (ht : Tile c d H K γ)
    (st : State (units q x H) (units q y K) c d a b h s t E)
    (hs : F ⊆ fibre E (phase c d) u)
    (W : (problem c d u x y H K h e F).Piece D A) (hw : 1 < W.T.card) :
    ∃ z ∈ F, Nonempty (Witness c d H K h D A z) := by
  obtain ⟨m,hm,n,hn,hne⟩ := one_lt_card.mp hw
  have hi := distinct_coordinates ht st (hs (W.included m hm)) (hs (W.included n hn))
    (fun h => hne (W.distinct hm hn h))
  have h0 := W.included _ W.origin
  obtain ⟨hl,hr⟩ := problem_tests st.hd W
  refine ⟨_,h0,⟨⟨W.P,W.Q,rfl,W.first,W.second,
    ⟨centred_varies (z := m) (w := n) hi.1,centred_varies (z := m) (w := n) hi.2⟩,
    ?_,centred_test (z := e.1) ?_,centred_test (z := e.2) ?_⟩⟩⟩
  · rw [(mem_filter.mp (hs h0)).2]
    exact W.main
  · simpa only [test,map_sub,substitute_first,substitute_C] using identity_iff.mp hl
  · simpa only [test,map_sub,substitute_second,substitute_C] using identity_iff.mp hr

end BoxMoments.Pairing
