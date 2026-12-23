module

public import BoxMoments.MapSpaces.Shared
public import BoxMoments.Modulus.Leading

/-!
# Partial-coefficient problems on the original and amplified curves

The same power is applied to the shared coefficients, the initial
function tuple and each contact multiplicity. The basis of the larger
space is constructed afresh and need not consist of powers.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces.Leading

open Poles Curve Deformations

variable {Z ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r e : ℕ}
    {S : Source} (U : Original S Z ι r) (a : Grid.rect d → Z) (D : S.α →₀ ℕ)

def coefficients {L : Type*} [Zero L] (a : Grid.rect d → Z) (z : Z → L) :=
  Modulus.extend d (z ∘ a)

def original (j : Fin r) : Problem S.k S.F S.α d where
  C := U.C
  s := D.support.card
  q := marks D
  m i := D (marks D i)
  B := U.H j
  n := (U.basis j).n
  b := (U.basis j).b
  independent x i h he := h ((U.basis j).independent x i he)
  bounded := (U.basis j).bounded
  c := coefficients a U.z
  initial := (U.basis j).vector (U.x j)

def lifted (e : ℕ) (j : Fin r) : Problem S.k S.F S.α d where
  C := U.C
  s := D.support.card
  q := marks D
  m i := e * D (marks D i)
  B i := e • U.H j i
  n := (U.lifted e j).n
  b := (U.lifted e j).b
  independent x i h he := h ((U.lifted e j).independent x i he)
  bounded := (U.lifted e j).bounded
  c t := (coefficients a U.z t)^e
  initial := (U.lifted e j).vector (fun i => U.x j i ^ e)

def power (he : 0 < e) (j) : Power (original U a D j) (lifted U a D e j) e where
  index := Equiv.refl _
  same _ := rfl
  orders _ := rfl
  poles _ := rfl
  coeff := rfl
  coord := funext fun i => (U.powered he j i).trans (congrArg (· ^ e) (U.original j i)).symm

variable [Fintype Z]

def base : Base d r where
  S := S
  profile := U.profile
  f := degree D
  site := original U a D
  common _ := total D

variable {U} {P : Selection U e} {M : Universal P} {D} (B : M.Pull D)

theorem coefficients_eq (he : 0 < e) (y : M.A.Point) (hy : B.cut.Meets y) :
    coefficients a (M.z y) = fun t => (coefficients a U.z t)^e := by
  funext t
  by_cases ht : t ∈ Grid.rect d
  · simpa only [coefficients,Modulus.extend,dite_eq_left ht,Function.comp_apply] using
      B.shared y hy (a ⟨t,ht⟩)
  simp only [coefficients,Modulus.extend,dite_eq_right ht,zero_pow he.ne']

end BoxMoments.MapSpaces.Leading
