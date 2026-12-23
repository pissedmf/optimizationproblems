module

public import BoxMoments.Relative.Lift

/-!
# Coordinate polarizations of the comparison lists

Read the pullback of the hyperplane bundle of each coordinate map using
the usual logarithmic projective height over the rationals. This gives
the shared base and all weighted site terms on the same open.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative

open Geometry Asymptotic LocalHeights Support Sections Families

variable {ι κ L : Type*} [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L} {G : Relative.Chart D r T}
    {B : Polarized G}

abbrev Base (D : Families.Patch V) (κ : Type*) := Fin D.E.P.k ⊕ κ

def base (z : G.Point) := Sum.elim z.b z.c

structure Coordinates (B : Polarized G) where
  divisor : D.E.P.Variables r ι κ → Div B.n
  nonnegative : ∀ j, 0 ≤ divisor j
  projective : ∀ j, B.T.represents (B.pull (divisor j))
    (fun z => primitive (Height.logHeight₁ (z.f.val (G.M.A.q (X j)))))

namespace Coordinates

variable (C : Coordinates B)

def H (j : Fin r) (i : ι) := C.divisor (Sum.inr (j,i))

def Z (a : Base D κ) := C.divisor (Sum.inl a)

theorem coordinate (i : D.E.P.Variables r ι κ) :
    B.Good (B.classes (C.divisor i)) (fun z => pole (put D.E.P z.b z.x z.c i)) := by
  apply B.extend
  have h := C.projective i
  have he (z : G.Point) : z.f.val (G.M.A.q (X i)) = ((put D.E.P z.b z.x z.c i : ℤ) : ℚ) := z.reads i
  simpa only [he,Birational.coordinate,pole] using h

theorem shared : B.Good (∑ j, B.classes (C.Z j)) (fun z => poles (base z)) :=
  Polarization.good_sum univ _ _ (fun j => C.coordinate (.inl j))

variable [Fintype ι]

theorem all :
    B.Good (∑ j, ∑ i, B.classes (C.H j i)) (fun z => ∑ j, poles (z.x j)) :=
  Polarization.good_sum univ _ _ (fun j =>
    Polarization.good_sum univ _ _ (fun i => C.coordinate (.inr (j,i))))

omit [Fintype ι] in
theorem weighted (j : Fin r) (s : Finset ι) (d : ι → ℕ) :
    B.Good (∑ i ∈ s, (d i : ℝ) • B.classes (C.H j i))
      (fun z => ∑ i ∈ s, (d i:ℝ) • pole (z.x j i)) :=
  Polarization.good_sum s _ _ (fun i =>
    (C.coordinate (.inr (j,i))).scale _ ⟨(d i:ℚ),by simp⟩)

def initial (F : Blowup B) := B.classes F.kd + (2:ℝ) • ∑ j, B.classes (C.Z j)

theorem initial_good (F : Blowup B) : B.Good (C.initial F)
    (fun z => F.before z + (2:ℝ) • poles (base z)) :=
  F.main.add (C.shared.scale 2 ⟨2,by simp⟩)

end Coordinates

end BoxMoments.Relative
