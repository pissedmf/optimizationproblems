module

public import BoxMoments.LocalHeights.Leading
public import BoxMoments.LocalHeights.Identity
public import BoxMoments.Deformations.Reduction

/-!
# Building all three height inputs

The models below require a shared list of bounded-height germs, an
inverse map in homogeneous coordinates and the metric and section data
of the comparison. The bounds are obtained uniformly in the input
tuples. The partial case uses the affine charts of the reduced maps.
The identity case uses Taylor maps at regular points. For clustered
contacts the expansion is constructed from the projected pole spaces,
marked parameters and contact equations.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Asymptotic Geometry Systems Cluster

variable {ι : Type*} [Fintype ι] {S : Scale} {V : Fibre S ι} {P : Parameters S}
    {r K N : ℕ} {pairs : Datum → Prop} {ρ : ℝ}

section Partial

variable [DecidableEq ι] {d : ι → ℕ}

structure LeadingModel (pairs : Datum → Prop) (V : Fibre S ι) (P : Parameters S)
    (d : ι → ℕ) (r : ℕ) where
  H : Sections.Model pairs (Option (Blocks ι r))
  R : Inverse P r ι (Grid.rect d)
  reductions : Deformations.Reductions d r H.classes
  charts : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) → Nonempty (Leading V d R H O)

def LeadingModel.realize (D : LeadingModel pairs V P d r) (hr : 3 ≤ r) (b : ℕ) :
    Geometry.Model pairs V d b r P.slope where
  H := D.H.heights
  movement := Deformations.moving D.reductions
  A := D.R.slope b
  positive := D.R.one_le b
  lift O h := by
    obtain ⟨Q⟩ := D.charts O h
    exact Q.bounds hr b

def LeadingModels (pairs : Datum → Prop) (d : ι → ℕ) :=
  ∀ (S : Scale) (V : Fibre S ι), ∃ P : Parameters S,
    ∀ r : ℕ, 3 ≤ r → Nonempty (LeadingModel pairs V P d r)

theorem LeadingModels.realize (D : LeadingModels pairs d) : Geometry.Models pairs d := by
  intro S V b
  obtain ⟨P,h⟩ := D S V
  refine ⟨P.slope,fun r hr => ?_⟩
  obtain ⟨M⟩ := h r hr
  exact ⟨M.realize hr b⟩

end Partial

open PathGeometry

variable {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}

structure PathModel (pairs : Datum → Prop) (V : Fibre S ι) (P : Parameters S)
    (hz : (0 : ι → ℕ) ∈ Λ) (K N : ℕ) (ρ : ℝ) (r : ℕ) where
  H : Sections.Model pairs (Option (Labels Λ r))
  R : Inverse P r ι (Entries Λ)
  reductions : Deformations.ClusterReductions Λ K N ρ r H.num
  charts : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) → Nonempty (Paths V hz K ρ R H O)

structure IdentityModel (pairs : Datum → Prop) (V : Fibre S ι) (P : Parameters S)
    (K r : ℕ) where
  H : Sections.Model pairs (Option Empty)
  R : Inverse P r ι Empty
  reductions : Deformations.ExactReductions ι K r H.num
  charts : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) → Nonempty (Identities V K R H O)

def PathModel.realize (D : PathModel pairs V P hz K N ρ r) (hr : 3 ≤ r) :
    PathGeometry.Model pairs V Λ hz K N ρ r P.slope where
  H := D.H.heights
  movement := D.reductions
  A := D.R.slope (Path.complexity Λ + 1)
  positive := D.R.one_le _
  lift O h := by
    obtain ⟨Q⟩ := D.charts O h
    exact Q.bounds hr _

def IdentityModel.realize (D : IdentityModel pairs V P K r) (hr : 3 ≤ r) :
    PathGeometry.IdentityModel pairs V K r P.slope where
  H := D.H.heights
  movement := D.reductions
  A := D.R.slope 1
  positive := D.R.one_le 1
  lift O h := by
    obtain ⟨Q⟩ := D.charts O h
    exact Q.bounds hr

structure PathModels (pairs : Datum → Prop) (Λ : Finset (ι → ℕ)) (K : ℕ) : Prop where
  congruences : ∀ (S : Scale) (V : Fibre S ι) (hz : (0 : ι → ℕ) ∈ Λ)
    (ρ : ℚ), 0 < ρ → ρ < 1/2 → ∀ N, Nonempty (Precision Λ K ρ N) →
      ∃ P : Parameters S, ∀ r : ℕ, 3 ≤ r → Nonempty (PathModel pairs V P hz K N ρ r)
  identities : ∀ (S : Scale) (V : Fibre S ι), Free V K →
    ∃ P : Parameters S, ∀ r : ℕ, 3 ≤ r → Nonempty (IdentityModel pairs V P K r)

theorem PathModels.realize (D : PathModels pairs Λ K) : PathGeometry.Models pairs Λ K where
  congruences S V h ρ hp hl n he := by
    obtain ⟨P,hP⟩ := D.congruences S V h ρ hp hl n he
    refine ⟨P.slope,fun r hr => ?_⟩
    obtain ⟨M⟩ := hP r hr
    exact ⟨M.realize hr⟩
  identities S V h := by
    obtain ⟨P,hP⟩ := D.identities S V h
    refine ⟨P.slope,fun r hr => ?_⟩
    obtain ⟨M⟩ := hP r hr
    exact ⟨M.realize hr⟩

end BoxMoments.LocalHeights
