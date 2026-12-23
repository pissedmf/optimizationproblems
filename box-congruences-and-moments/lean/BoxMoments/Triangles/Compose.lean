module

public import BoxMoments.Triangles.PairSites

/-!
# Composition for a short pair and its missing coordinate
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {X Y Z d n k G : ℕ} {E : Points} {α β δ : ℝ}
  (W : T.First E d) (V : PlanarPiece (above W) (secondary W) n)

theorem outer :
    T.left.Solves (W.P.comp V.P) V.Q ∧ T.right.Solves (W.Q.comp V.P) V.Q := by
  let f := compRingHom V.P
  have hx : f Polynomial.X = V.P := X_comp
  have h := V.equations
  simp only [secondary,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,identity_dvd] at h
  have hl := T.left.at_line W.P f V.Q
  have hr := T.right.at_line W.Q f V.Q
  rw [hx] at hl hr
  rw [hl,hr] at h
  exact h

theorem compose (hd : 1 ≤ d) :
    ∃ R : T.Curve E (d*n), R.nodes = V.nodes := by
  have he := outer W V
  have hw (i : ℤ) (hi : i ∈ V.nodes) :
      V.P.eval i ∈ W.nodes ∧ (W.P.eval (V.P.eval i),W.Q.eval (V.P.eval i),V.Q.eval i) ∈ E :=
    mem_above W (V.point i hi)
  refine ⟨⟨W.P.comp V.P,W.Q.comp V.P,V.Q,V.nodes,?_,?_,?_,?_,
    V.second.trans (Nat.le_mul_of_pos_left _ hd),(primary W).map (compRingHom V.P),he.1,he.2⟩,rfl⟩
  · intro i hi
    rw [param3,eval_comp,eval_comp]
    exact (hw i hi).2
  · intro i hi j hj hij
    simp only [param3,eval_comp,Prod.mk.injEq] at hij
    exact V.inj hi hj (Prod.ext (W.inj (hw i hi).1 (hw j hj).1
      (Prod.ext hij.1 hij.2.1)) hij.2.2)
  · rw [natDegree_comp]
    exact Nat.mul_le_mul W.first V.first
  rw [natDegree_comp]
  exact Nat.mul_le_mul W.second V.first

end BoxMoments.Periods.Triangle
