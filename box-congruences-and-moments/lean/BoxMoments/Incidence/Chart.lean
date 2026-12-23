module

public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The smooth affine open of an integral presentation

For a square minor, invert its determinant in the quotient. Composing
the presentation with a presentation for this localization gives a
standard smooth algebra of the predicted relative dimension.
-/

@[expose] public section

noncomputable section

open Algebra MvPolynomial

namespace BoxMoments.Incidence

variable {ι κ A : Type*} [Finite ι] [Finite κ] [CommRing A]

theorem open_smooth (P : PreSubmersivePresentation ℤ A ι κ) :
    IsStandardSmoothOfRelativeDimension (Nat.card ι - Nat.card κ) ℤ
      (Localization.Away P.jacobian) := by
  let S := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.localizationAway S P.jacobian
  have hu : IsUnit ((Q.comp P).jacobian) := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,Algebra.smul_def]
    unfold Q
    rw [PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit P.jacobian).mul
      (IsLocalization.Away.algebraMap_isUnit P.jacobian)
  let W : SubmersivePresentation ℤ S (Unit ⊕ ι) (Unit ⊕ κ) := ⟨Q.comp P,hu⟩
  apply W.isStandardSmoothOfRelativeDimension
  change (Q.comp P).dimension = _
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [Presentation.dimension]

variable {f : κ → MvPolynomial ι ℤ}

abbrev quotient (f : κ → MvPolynomial ι ℤ) :=
  MvPolynomial ι ℤ ⧸ Ideal.span (Set.range f)

def presentation (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) :
    PreSubmersivePresentation ℤ (quotient f) ι κ :=
  PreSubmersivePresentation.naive e e.injective

abbrev chart (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) :=
  Localization.Away (presentation f e).jacobian

theorem smooth (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) :
    IsStandardSmoothOfRelativeDimension (Nat.card ι - Nat.card κ) ℤ (chart f e) :=
  open_smooth (presentation f e)

end BoxMoments.Incidence
