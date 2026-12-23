module

public import BoxMoments.Surface.Threshold
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The generic point in each boundary chart

Eliminate the fourth affine coordinate on the hyperplane. At a generic
point choose the first moving pencil in the chart to dehomogenize and
divide out its value from the remaining moving coordinates. This gives
an inverse over the function field, so no affine equation is lost.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Surface.Boundary

abbrev FunctionField := FractionRing Affine

def x : Fin 4 → Affine := ![X 0,X 1,X 2,-(X 0+X 1+X 2)]

theorem affine_coordinate (i : Fin 3) : x i.castSucc = X i := by
  fin_cases i <;> rfl

theorem nonzero (i : Fin 4) : x i ≠ 0 := by
  fin_cases i
  · exact X_ne_zero 0
  · exact X_ne_zero 1
  · exact X_ne_zero 2
  intro he
  have h := congrArg (eval (fun _ => (1:ℂ))) he
  change eval (fun _ : Fin 3 => (1:ℂ)) (-(X 0+X 1+X 2)) = eval _ 0 at h
  norm_num at h

def generic (i : Fin 4) := algebraMap Affine FunctionField (x i)

theorem generic_ne (i) : generic i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Affine FunctionField)).mpr (nonzero i)

theorem total : ∑ i, generic i = 0 := by
  rw [Fin.sum_univ_four]
  simp [generic,x]

variable (A : Label)

def values (i : Fin 4) := generic ((reorder A).symm i)

def parameters (i : Fin 2) : FunctionField :=
  if i.val < (size A).val then values A i.succ.castSucc else values A i.succ.castSucc / values A 0

def readCoeff : R →+* FunctionField :=
  eval₂Hom ((algebraMap Affine FunctionField).comp C) (parameters A)

def back : Polynomial R →+* FunctionField :=
  Polynomial.eval₂RingHom (readCoeff A) (values A 0)

theorem back_C (u : R) : back A (Polynomial.C u) = readCoeff A u :=
  Polynomial.eval₂_C _ _

theorem back_X : back A Polynomial.X = values A 0 := Polynomial.eval₂_X _ _

theorem back_entry (i : Fin 2) :
    back A (entry (size A) i) = values A i.succ.castSucc := by
  have hv : values A 0 ≠ 0 := generic_ne _
  rw [entry]
  split
  next h => simp [back_C,readCoeff,parameters,h]
  next h => simp [back_C,back_X,readCoeff,parameters,h,hv]

theorem back_row (i : Fin 4) : back A (row (size A) i) = values A i := by
  fin_cases i
  · exact back_X _
  · exact back_entry A 0
  · exact back_entry A 1
  have he : ∑ i, values A i = 0 :=
    (Equiv.sum_comp (reorder A).symm generic).trans total
  rw [Fin.sum_univ_four] at he
  change back A (-(Polynomial.X + entry (size A) 0 + entry (size A) 1)) = values A 3
  rw [map_neg,map_add,map_add,back_X,back_entry,back_entry]
  exact neg_eq_of_add_eq_zero_right he

theorem back_chart (i) : back A (chart A i) = generic i := by
  rw [chart,Function.comp_apply,back_row,values,Equiv.symm_apply_apply]

end BoxMoments.Surface.Boundary
