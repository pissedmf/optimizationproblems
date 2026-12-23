module

public import BoxMoments.Geometry.Height
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Rational points and the exceptional set in (V)

Use sections over Spec ℚ and the Zariski generic point of an integral scheme.
This file extends the companion modular-hyperbolas treatment to require an
explicit projective embedding. A class of fixed pairs must specify which height functions, boundaries and
local contact sets arise from the geometry of Section 4. These conditions
are external. The equivalence below deals with the quantifiers, the exceptional
set, and the passage to the filter used by the rest of the development.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Geometry

open AlgebraicGeometry CategoryTheory Filter Topology

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective n-space over the rationals. -/
abbrev projectiveSpace (n : ℕ) := Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℚ)

abbrev rationalBase := Spec (CommRingCat.of ℚ)

/-- A rational point away from a closed boundary. -/
def InteriorPoint {X : Scheme.{0}} (π : X ⟶ rationalBase) (D : Set X) :=
  {x : rationalBase ⟶ X // x ≫ π = 𝟙 rationalBase ∧ x default ∉ D}

/-- A fixed scheme with the numerical data in (V). The two functions are
intended to be heights for K+D and A. The contact set is intended to consist
of primes of boundary reduction outside the omitted places. -/
structure FixedPair where
  X : Scheme.{0}
  π : X ⟶ rationalBase
  smooth : Smooth π
  proper : IsProper π
  projective : ∃ n, ∃ f : X ⟶ projectiveSpace n, IsClosedImmersion f
  integral : IsIntegral X
  geometric : GeometricallyIntegral π
  D : Set X
  closed : IsClosed D
  properBoundary : D ≠ Set.univ
  omitted : Finset ℕ
  contacts : InteriorPoint π D → Finset ℕ
  prime : ∀ x, ∀ p ∈ contacts x, p.Prime
  outside : ∀ x, Disjoint (contacts x) omitted
  hKD : InteriorPoint π D → ℝ
  hA : InteriorPoint π D → ℝ

namespace FixedPair

variable (Y : FixedPair)

/-- The supporting point of a rational section. -/
def point (x : InteriorPoint Y.π Y.D) : Y.X := x.val default

/-- Each prime contributes once, regardless of the order of contact. -/
def count (x : InteriorPoint Y.π Y.D) : ℝ :=
  ∑ p ∈ Y.contacts x, Real.log (p : ℝ)

/-- Pull back Zariski neighbourhoods of the generic point to rational points.
This definition also works when rational points are not dense. -/
def datum : Datum :=
  letI : IsIntegral Y.X := Y.integral
  ⟨InteriorPoint Y.π Y.D, comap Y.point (𝓝 (genericPoint Y.X)), Y.hKD, Y.count, Y.hA⟩

/-- A property holds generically exactly when it holds off some proper
Zariski closed set of the fixed scheme. -/
theorem eventually_iff (P : InteriorPoint Y.π Y.D → Prop) :
    (∀ᶠ x in Y.datum.generic, P x) ↔
    ∃ Z : Set Y.X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x, Y.point x ∉ Z → P x := by
  let : IsIntegral Y.X := Y.integral
  change {x | P x} ∈ comap Y.point (𝓝 (genericPoint Y.X)) ↔ _
  rw [mem_comap]
  constructor
  · rintro ⟨T, ht, h⟩
    obtain ⟨U, hUT, ho, hu⟩ := mem_nhds_iff.mp ht
    refine ⟨Uᶜ, ho.isClosed_compl, ?_, fun x hx => h (hUT (not_not.mp hx))⟩
    intro he
    exact (show genericPoint Y.X ∈ Uᶜ from he.symm ▸ Set.mem_univ _) hu
  · rintro ⟨Z, hz, hne, h⟩
    refine ⟨Zᶜ, hz.isOpen_compl.mem_nhds ?_, fun x hx => h x hx⟩
    change genericPoint Y.X ∉ Z
    intro hg
    exact hne (Set.eq_univ_of_univ_subset ((genericPoint_spec Y.X).mem_closed_set_iff hz |>.mp hg))

/-- The rational-point formula (V), including its proper exception. -/
def inequality : Prop :=
  ∀ η : ℚ, 0 < η → ∃ Z : Set Y.X, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∃ C : ℝ, ∀ x, Y.point x ∉ Z → Y.hKD x ≤ Y.count x + (η : ℝ) * Y.hA x + C

/-- Quantifying over a class of fixed pairs in the formal reduction. -/
def dataOf (pairs : FixedPair → Prop) (Y : Datum) : Prop :=
  ∃ X : FixedPair, pairs X ∧ X.datum = Y

theorem truncated_iff (pairs : FixedPair → Prop) :
    Truncated (dataOf pairs) ↔ ∀ X : FixedPair, pairs X → X.inequality := by
  constructor
  · intro h X hx η hη
    obtain ⟨C, hc⟩ := h X.datum ⟨X, hx, rfl⟩ η hη
    obtain ⟨Z, hz, hp, hZ⟩ := (X.eventually_iff _).mp hc
    exact ⟨Z, hz, hp, C, hZ⟩
  · rintro h _ ⟨X, hx, rfl⟩ η hη
    obtain ⟨Z, hz, hp, C, hc⟩ := h X hx η hη
    exact ⟨C, (X.eventually_iff _).mpr ⟨Z, hz, hp, hc⟩⟩

/-- The degree and discriminant simplification for rational sections.
The hypothesis already refers to the chosen model, heights, and counts.
Identifying these with a bounded-degree theorem is a separate obligation. -/
theorem of_degree_one
    (h : ∀ ε : ℝ, 0 < ε → ∃ Z : Set Y.X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∃ C : ℝ, ∀ x, Y.point x ∉ Z → Module.finrank ℚ ℚ ≤ 1 →
        Y.hKD x ≤ Real.log |(NumberField.discr ℚ : ℝ)| / Module.finrank ℚ ℚ +
          Y.count x + ε * Y.hA x + C) : Y.inequality := by
  intro η hη
  obtain ⟨Z, hz, hp, C, hc⟩ := h η (by exact_mod_cast hη)
  refine ⟨Z, hz, hp, C, fun x hx => ?_⟩
  simpa using hc x hx (by simp)

end FixedPair

end BoxMoments.Geometry
