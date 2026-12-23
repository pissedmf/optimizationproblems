module

public import BoxMoments.Relative.Specialize

/-!
# What is supplied to simultaneous resolution

The graph, the open to be preserved and the ideals are fixed here,
including in the case of exact equations where no principalization
of evaluations is needed. The existence of the smooth model with the
requested divisor, metric and spreading data is a geometric input.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative.Prepared

open Asymptotic Geometry Families LocalHeights Support

variable {ι κ L : Type*} [Fintype κ] [Fintype L]
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    {T : Tests ι κ L} (P : Prepared D r T)

/-- The affine graph and the centre on the open to be preserved. -/
structure OpenConditions : Prop where
  integral : P.graph.IsPrime
  inverse : ∃ e : (P.Graph ⧸ P.graph) ≃+* P.M.R,
    ∀ i, e (Ideal.Quotient.mk P.graph (X i)) = P.functions i
  prime : P.M.center.IsPrime
  single : ∀ A : Families.Model V D.E.P 1 κ, Nonempty ((P.M.R ⧸ P.M.center) ≃+* A.R)
  meets : P.denominator ∉ P.M.center
  outside : ∃ f ∈ P.M.center, P.denominator * f ≠ 0

theorem open_conditions [Fintype ι] (hr : 3 ≤ r) : P.OpenConditions := by
  let j : Fin r := ⟨0,by omega⟩
  let A := Families.model V D.E.P 1 κ
  exact ⟨P.graph_prime,⟨P.projection,P.recover⟩,P.M.prime_center A j,
    fun B => ⟨P.M.quotient B j⟩,P.meets,P.off_center (by omega)⟩

variable [Fintype ι]

section Partial

variable [DecidableEq ι] {d : ι → ℕ} (A : Prepared D r (partials d))

structure PartialConditions : Prop extends A.OpenConditions where
  first : A.unitOn A.first
  extra : ∀ a, A.unitOn (A.further a)

theorem partial_conditions (hr : 3 ≤ r) : A.PartialConditions :=
  ⟨A.open_conditions hr,A.first_unit ⟨0,by omega⟩,A.further_unit⟩

end Partial

section Clustered

variable {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    (A : Prepared D r (Systems.tests Λ hz))

structure PathConditions (K N : ℕ) : Prop extends A.OpenConditions where
  first : A.unitOn A.common
  each : ∀ j, A.unitOn (A.testsAt K j)
  power : A.words K N = (∏ j, A.testsAt K j) ^ N
  extra : A.unitOn (A.added K N)

theorem path_conditions (hr : 3 ≤ r) (K N : ℕ) : A.PathConditions K N :=
  ⟨A.open_conditions hr,A.common_unit ⟨0,by omega⟩ ⟨0,hz⟩,
    A.tests_unit K,A.words_eq K N,A.added_unit K N⟩

end Clustered

end BoxMoments.Relative.Prepared
