module

public import BoxMoments.Dimension.Family

/-!
# Equations imposed on an affine chart of the space of maps

The parameters, boundary components and common evaluation divisor give
three lists. Each parameter map to the projective line contributes
twice its pulled-back degree plus one. A fixed source subscheme contributes
its length. The third list is empty for identities.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Deformations

open Dimension

structure Profile where
  dim : ℕ
  genus : ℕ
  canonical : ℤ
  b : ℕ
  u : ℕ
  base : Fin b → ℕ
  boundary : Fin u → ℕ

namespace Profile

variable (C : Profile)

def constant : ℝ := (C.dim:ℝ) * (1-C.genus) - C.b

def degree : ℝ := C.canonical + (∑ i, (C.boundary i:ℝ)) + 2 * ∑ i, (C.base i:ℝ)

abbrev Fixed (e : ℕ) := Σ i, Fin (2 * (e * C.base i) + 1)

abbrev Boundary (e : ℕ) := Σ i, Fin (e * C.boundary i)

abbrev Conditions (e f : ℕ) := C.Fixed e ⊕ C.Boundary e ⊕ Fin f

theorem count (e f : ℕ) :
    (Fintype.card (C.Conditions e f) : ℝ) =
      2 * e * (∑ i, (C.base i:ℝ)) + C.b + (e:ℝ) * (∑ i, (C.boundary i:ℝ)) + f := by
  simp only [Conditions,Fixed,Boundary,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,
    Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_id,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum]
  ring

end Profile

variable {k : Type*} [Field k] {C : Profile} {e f : ℕ}

structure Chart (k : Type*) [Field k] (C : Profile) (e f : ℕ) where
  m : ℕ
  ideal : Ideal (MvPolynomial (Fin m) k)
  x : Fin m → k
  through : x ∈ zeroLocus k ideal
  base : C.Fixed e → MvPolynomial (Fin m) k
  boundary : C.Boundary e → MvPolynomial (Fin m) k
  contact : Fin f → MvPolynomial (Fin m) k
  fixed : ∀ i, eval x (base i) = 0
  poles : ∀ i, eval x (boundary i) = 0
  zeros : ∀ i, eval x (contact i) = 0

namespace Chart

variable (A : Chart k C e f)

def equations : C.Conditions e f → MvPolynomial (Fin A.m) k :=
  Sum.elim A.base (Sum.elim A.boundary A.contact)

theorem satisfied (i) : eval A.x (A.equations i) = 0 := by
  rcases i with x|y|z
  · exact A.fixed x
  · exact A.poles y
  exact A.zeros z

def family : Family k where
  vars := A.m
  ideal := A.ideal
  origin := A.x
  through := A.through
  count := Fintype.card (C.Conditions e f)
  equations := A.equations ∘ (Fintype.equivFin _).symm
  fixed _ := A.satisfied _

theorem charges :
    (A.family.count:ℝ) =
      2 * e * (∑ i, (C.base i:ℝ)) + C.b + (e:ℝ) * (∑ i, (C.boundary i:ℝ)) + f :=
  C.count e f

end Chart

end BoxMoments.Deformations
