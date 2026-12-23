module

public import BoxMoments.Vojta.Upstream
public import BoxMoments.Geometry.Fixed
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Rational sections in the bounded-degree theorem

A rational section gives an algebraic point whose minimal intermediate
field in the chosen algebraic closure is the bottom field. This avoids
assuming an abstract identification of the two point types.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta

namespace BoxMoments.Vojta

open Geometry

abbrev ground := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))

local instance : NumberField ground := NumberField.of_module_finite ℚ ground

variable {Y : FixedPair}

/-- Base extension of a rational section. -/
def extend (x : InteriorPoint Y.π Y.D) (F : Type) [Field F] [Algebra ℚ F] :
    Pt Y.π F :=
  ⟨spMap (algebraMap ℚ F) ≫ x.val, by rw [Category.assoc, x.property.1, Category.comp_id]⟩

def geometric (x : InteriorPoint Y.π Y.D) : AlgPt Y.π := extend (Y := Y) x (AlgebraicClosure ℚ)

/-- A minimal field of definition with degree one, in the upstream sense. -/
def definitionField (x : InteriorPoint Y.π Y.D) : FieldOfDefinition (geometric (Y := Y) x) where
  F := ground
  num := inferInstance
  finite := inferInstance
  desc := extend (Y := Y) x ground
  extends_eq := by
    change spMap ground.val.toRingHom ≫ spMap (algebraMap ℚ ground) ≫ x.val =
      spMap (algebraMap ℚ (AlgebraicClosure ℚ)) ≫ x.val
    unfold spMap
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  minimal _ _ _ := bot_le

theorem support (x : InteriorPoint Y.π Y.D) :
    supp (geometric (Y := Y) x).val = Y.point x := by
  let z : rationalBase :=
    spMap (algebraMap ℚ (AlgebraicClosure ℚ)) (IsLocalRing.closedPoint (AlgebraicClosure ℚ))
  exact congrArg (fun t : rationalBase => x.val t) (Subsingleton.elim z default)

theorem degree : Module.finrank ℚ ground = 1 := IntermediateField.finrank_bot

theorem discr_zero : normalizedLogDiscriminant ground = 0 := by
  unfold normalizedLogDiscriminant
  rw [discr_eq_discr_of_algEquiv ground (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ))]
  simp

end BoxMoments.Vojta
