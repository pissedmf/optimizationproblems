module

public import BoxMoments.MapSpaces.Evaluations
public import BoxMoments.MapSpaces.Cartier
public import BoxMoments.Deformations.Estimate

/-!
# The affine chart after imposing all three families of equations

Tangent and obstruction theory and Riemann–Roch apply on the original
chart. Their input does not mention the equations of the constrained
locus. The degree of the common divisor is charged just once.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces

open Deformations Dimension

variable {k : Type*} [Field k] {A : Affine k} {P : Profile} {e f : ℕ}

structure Theory (A : Affine k) (P : Profile) (e : ℕ) where
  h0 : ℕ
  h1 : ℕ
  chi : (h0:ℤ) - h1 = -(e:ℤ) * P.canonical + P.dim * (1 - (P.genus:ℤ))
  obstruction : (h0:ℕ∞) ≤ (atIdeal A.I A.x).height + h1

structure Cut (A : Affine k) (P : Profile) (e f : ℕ) where
  base : ∀ i, A.Equations (2*(e*P.base i)+1)
  boundary : ∀ i, A.Equations (e*P.boundary i)
  common : A.Equations f

namespace Cut

variable (D : Cut A P e f)

def chart : Chart k P e f where
  m := A.m
  ideal := A.I
  x := A.x
  through := A.through
  base i := (D.base i.1).polynomials i.2
  boundary i := (D.boundary i.1).polynomials i.2
  contact := D.common.polynomials
  fixed i := (D.base i.1).at_origin i.2
  poles i := (D.boundary i.1).at_origin i.2
  zeros := D.common.at_origin

def tangent (H : Theory A P e) : Tangent D.chart :=
  ⟨H.h0,H.h1,H.chi,H.obstruction⟩

def Meets (z : A.Point) : Prop :=
  (∀ i, (D.base i).Holds z) ∧ (∀ i, (D.boundary i).Holds z) ∧ D.common.Holds z

theorem origin : D.Meets A.origin :=
  ⟨fun i => (D.base i).through,fun i => (D.boundary i).through,D.common.through⟩

theorem meets {z : Fin A.m → k} (hz : z ∈ D.chart.family.locus) :
    D.Meets ⟨z,hz.1⟩ := by
  have hit (i : P.Conditions e f) : eval z (D.chart.equations i) = 0 := by
    obtain ⟨j,rfl⟩ := (Fintype.equivFin _).symm.surjective i
    exact hz.2 j
  exact ⟨fun i => (D.base i).holds _ (fun j => hit (.inl ⟨i,j⟩)),
    fun i => (D.boundary i).holds _ (fun j => hit (.inr (.inl ⟨i,j⟩))),
    D.common.holds _ (fun j => hit (.inr (.inr j)))⟩

end Cut

end BoxMoments.MapSpaces
