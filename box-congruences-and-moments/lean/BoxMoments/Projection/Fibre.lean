module

public import BoxMoments.Projection.Gradient

/-!
# The quotient map and its integer fibres

The projected coordinates have full image in the plane. Each fibre
is a single integral line with the prescribed primitive direction.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection.Basis

open Periods

variable {v : Triple} (D : Basis v)

def lift (p : ℤ × ℤ) (k : ℤ) : Triple :=
  (one D.left*p.1 + one D.right*p.2 + one v*k,
    two D.left*p.1 + two D.right*p.2 + two v*k,
    three D.left*p.1 + three D.right*p.2 + three v*k)

theorem lift_project (x : Triple) : D.lift (D.project x) (dot D.t x) = x :=
  Prod.ext (D.inverse x one (by simp))
    (Prod.ext (D.inverse x two (by simp)) (D.inverse x three (by simp)))

theorem project_lift (p : ℤ × ℤ) (k : ℤ) :
    D.project (D.lift p k) = p ∧ dot D.t (D.lift p k) = k := by
  have h := D.determinant
  have he : v = cross D.a D.b := D.normal.symm
  simp only [project,lift,left,right,Prod.ext_iff,dot,cross,one,two,three,
    congrArg Prod.fst he,congrArg Prod.snd he] at *
  exact ⟨⟨by linear_combination p.1*h,by linear_combination p.2*h⟩,
    by linear_combination k*h⟩

theorem fibre (x : Triple) (p : ℤ × ℤ) :
    D.project x = p ↔ ∃! k, D.lift p k = x := by
  constructor
  · rintro rfl
    refine ⟨_,D.lift_project x,?_⟩
    intro k hk
    exact (D.project_lift (D.project x) k).2.symm.trans (congrArg (dot D.t) hk)
  rintro ⟨k,rfl,_⟩
  exact (D.project_lift p k).1

end BoxMoments.Projection.Basis
