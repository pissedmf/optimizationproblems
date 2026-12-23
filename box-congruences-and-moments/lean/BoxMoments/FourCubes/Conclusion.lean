module

public import BoxMoments.FourCubes.Boundary

/-!
# A limitation of the four-reading selection rule

Each reading pays an arbitrarily large factor at the volume boundary.
This is a statement about the computed budget, not the actual moment.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.FourCubes

open Triples Adelic

theorem limitation (B : ℕ) :
    ∃ (P : Pattern) (c : Index → ZMod P.Q) (H : Index → ℕ),
      (∀ r, B < P.p r) ∧ (∀ i, IsUnit (c i) ∧ addOrderOf (c i) = P.Q) ∧
      (∀ i, 0 < H i) ∧ Function.Injective H ∧ (∏ i, H i) = P.Q ∧
      pair ∈ equalPairs (box (fun i => units P.Q 0 (H i))) (part c univ) ∧
      ∀ r, price P.Q.primeFactors (levels c) (columns c pair) r = P.p r ∧
        B * amount c univ (addOrderOf (Triples.read c pair r)) < ∏ i, H i := by
  obtain ⟨P,hP⟩ := Pattern.unbounded B
  refine ⟨P,P.coeff,P.widths,hP,fun i => ⟨P.unit i,P.order i⟩,P.positive,P.distinct,
    P.boundary,P.diagonal,fun r => ⟨P.exact_price r,?_⟩⟩
  rw [P.boundary]
  exact (Nat.mul_lt_mul_of_pos_right (hP r) (amount_pos _ _ _)).trans_eq (P.amount_eq r)

end BoxMoments.FourCubes
