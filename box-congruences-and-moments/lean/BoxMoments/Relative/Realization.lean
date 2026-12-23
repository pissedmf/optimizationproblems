module

public import BoxMoments.Relative.Resolution
public import BoxMoments.Pullbacks.LeadingReduction
public import BoxMoments.Pullbacks.Paths
public import BoxMoments.Pullbacks.Identity

/-!
# From compactifications and curve data to the three arithmetic models

In each case we first prepare a smooth open of the support, and thereby
fix one tuple of parameters. For every number of copies we construct a
geometrically integral affine family, with a nonempty active diagonal.
The geometric inputs are requested only after proving the ideal
and open conditions on this family. The data of the arithmetic
models, including the choice of the shared slope, are outputs.
Pullbacks computes the degrees and MapSpaces constructs the constrained
families. The inputs here use neither the comparison weights nor (V).
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Geometry Asymptotic LocalHeights Support Systems PathGeometry

variable {ι : Type*} [Fintype ι] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r K N : ℕ} {pairs : FixedPair → Prop}

section Partial

variable [DecidableEq ι] {d : ι → ℕ}

structure Leading.Input (pairs : FixedPair → Prop) (P : Prepared D r (partials d)) where
  C : Compactification P
  R : Resolution pairs C.chart
  A : Leading.Graphs R
  curves : Pullbacks.Leading.Curves A

def PartialGeometry (pairs : FixedPair → Prop) (d : ι → ℕ) :=
  ∀ (S : Scale) (V : Fibre S ι) (D : Families.Patch V) (r : ℕ), 3 ≤ r →
    ∀ P : Prepared D r (partials d), P.PartialConditions → Nonempty (Leading.Input pairs P)

theorem PartialGeometry.models (H : PartialGeometry pairs d) :
    LeadingModels (FixedPair.dataOf pairs) d := by
  intro S V
  obtain ⟨D⟩ := Families.prepare V
  refine ⟨D.E.P,fun r hr => ?_⟩
  let P := affine D r (partials d)
  obtain ⟨M⟩ := H S V D r hr P (P.partial_conditions hr)
  exact ⟨Leading.model M.A hr (Pullbacks.Leading.reductions M.curves)⟩

end Partial

variable {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}

structure Paths.Input (pairs : FixedPair → Prop) (P : Prepared D r (Systems.tests Λ hz))
    (K N : ℕ) where
  C : Compactification P
  R : Resolution pairs C.chart
  A : Paths.Graphs R K N
  curves : Pullbacks.Paths.Curves A

structure Identity.Input (pairs : FixedPair → Prop) (P : Prepared D r (empty ι)) where
  C : Compactification P
  R : Resolution pairs C.chart
  A : Coordinates R.B
  curves : Pullbacks.Identity.Curves R A

structure PathInputs (pairs : FixedPair → Prop) (Λ : Finset (ι → ℕ)) (K : ℕ) : Prop where
  clustered : ∀ (S : Scale) (V : Fibre S ι) (D : Families.Patch V)
    (hz : (0 : ι → ℕ) ∈ Λ) (N r : ℕ), 3 ≤ r →
      ∀ P : Prepared D r (Systems.tests Λ hz), P.PathConditions K N →
        Nonempty (Paths.Input pairs P K N)
  exact : ∀ (S : Scale) (V : Fibre S ι) (D : Families.Patch V), D.avoids K →
    ∀ r, 3 ≤ r → ∀ P : Prepared D r (empty ι), P.OpenConditions →
      Nonempty (Identity.Input pairs P)

theorem PathInputs.models (H : PathInputs pairs Λ K) :
    PathModels (FixedPair.dataOf pairs) Λ K where
  congruences S V hz ρ _ _ n _ := by
    obtain ⟨D⟩ := Families.prepare V
    refine ⟨D.E.P,fun r hr => ?_⟩
    let P := affine D r (Systems.tests Λ hz)
    obtain ⟨M⟩ := H.clustered S V D hz n r hr P (P.path_conditions hr K n)
    exact ⟨Paths.model M.A ρ hr (Pullbacks.Paths.reductions M.curves ρ)⟩
  identities S V h := by
    obtain ⟨D,hD⟩ := Families.Patch.exact_open h
    refine ⟨D.E.P,fun r hr => ?_⟩
    let P := affine D r (empty ι)
    obtain ⟨M⟩ := H.exact S V D hD r hr P (P.open_conditions hr)
    exact ⟨Identity.model M.R M.A hr (Pullbacks.Identity.reductions hD M.curves)⟩

end BoxMoments.Relative
