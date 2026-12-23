module

public import BoxMoments.Surface.Generic
public import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# The place at infinity in the eleven generic charts

An affine equation becomes a polynomial over the function field of
the boundary component. Its order in the local parameter is the
negative of the degree in the inverse parameter. We also compute the
multiplicative valuation supplied by Mathlib.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Classical

namespace BoxMoments.Surface.Boundary

def lift : Affine →+* Form := (rename Fin.castSucc).toRingHom

def toChart (A : Label) := (restrict A).comp lift

theorem inverse (A : Label) :
    (back A).comp (toChart A) = algebraMap Affine FunctionField := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change back A (restrict A (rename Fin.castSucc (C a))) = _
    rw [rename_C,restrict,eval₂Hom_C,RingHom.comp_apply,back_C,readCoeff,eval₂Hom_C]
    rfl
  intro i
  change back A (restrict A (rename Fin.castSucc (X i))) = _
  rw [rename_X,restrict,eval₂Hom_X',back_chart,generic,affine_coordinate]

theorem injective (A : Label) : Function.Injective (toChart A) := by
  have h : Function.Injective ((back A).comp (toChart A)) := by
    rw [inverse]
    exact IsFractionRing.injective _ _
  exact fun _ _ he => h (congrArg (back A) he)

abbrev Residue := FractionRing R

def equation (f : Affine) (A : Label) :=
  Polynomial.map (algebraMap R Residue) (toChart A f)

def rational (f : Affine) (A : Label) :=
  algebraMap (Polynomial Residue) (RatFunc Residue) (equation f A)

theorem equation_ne {f : Affine} (hf : f ≠ 0) (A : Label) : equation f A ≠ 0 :=
  (Polynomial.map_ne_zero_iff (IsFractionRing.injective R Residue)).mpr
    ((map_ne_zero_iff _ (injective A)).mpr hf)

theorem degree (f : Affine) (A : Label) :
    (equation f A).natDegree = (restrict A (lift f)).natDegree :=
  Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R Residue) _

theorem valuation {f : Affine} (hf : f ≠ 0) (A : Label) :
    RatFunc.inftyValuation Residue (rational f A) =
      WithZero.exp ((restrict A (lift f)).natDegree:ℤ) := by
  rw [← degree]
  exact RatFunc.inftyValuation.polynomial Residue (equation_ne hf A)

def order (f : Affine) (A : Label) : ℤ := -(rational f A).intDegree

theorem ord_eq (f : Affine) (A : Label) : (order f A:ℝ) = -poles (lift f) A := by
  rw [order,rational,RatFunc.intDegree_polynomial,degree,poles]
  norm_cast

end BoxMoments.Surface.Boundary
