module

public import BoxMoments.Factors.Exact
public import BoxMoments.Factors.Gain

/-!
# The dimension bound for separate factors with multiplicative contacts
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Factors.Marks

open Poles Dimension

variable {k F ι α : Type*} [Field k] [Field F] [Algebra k F] {D : Factors.Family k F ι}
    (M : Marks D α) [Fintype ι] [DecidableEq ι] [IsAlgClosed k]

theorem contact (ha : D.initial ∈ M.locus) (h : M.budget < M.residual) :
    localDim (pack '' M.locus) (pack D.initial) ≤ (Fintype.card ι:ℕ∞) * M.s := by
  rw [← M.solution_eq] at ha ⊢
  obtain ⟨g,hg⟩ := freeze ha
  suffices (D.fixed M.conditions g).Finite by
    simpa [Factors.Family.dimension] using D.cut_bound M.conditions g ha this
  by_contra hinf
  obtain ⟨y,hy⟩ := Poles.limit hinf
  have hx := D.leading_ne hy
  let x := value D.b (num y)
  have h₁ (p : Fin M.s) : M.m p - M.coeffCost p ≤
      ∑ i ∈ escaping y, D.d i * M.C.charge (M.B i) (x i) (M.q p) := by
    apply charge ha
    exact gain ha p _ x (D.term (affine y)) hx
      (fun i hi => hg p i _ (D.retain hy p i (mem_compl.mp hi))) (D.boundary hy)
  apply h.not_ge
  refine (sum_le_sum (s := univ) fun p _ => h₁ p).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => D.d i * Curve.degree (M.B i))
    (subset_univ (escaping y)) (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (Curve.contacts (M.bounded (num y) i) (hx i hi) M.q)

end BoxMoments.Factors.Marks
