module

public import BoxMoments.MapSpaces.Selection

/-!
# Geometric data of a universal map on an affine neighborhood

The inputs here are local data of the unrestricted family. These
include constancy of degrees, the universal evaluations at the chosen
marks, finite restrictions of local equations, and the background
dimension theorems. No projection to a polynomial solution locus or
data on the dimension after cutting are required.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces

open Poles Curve Deformations

variable {Z ι : Type*} [Fintype Z] {r e : ℕ} {S : Source}
    {U : Original S Z ι r} {P : Selection U e}

structure Universal (P : Selection U e) where
  A : Affine S.k
  theory : Theory A U.profile e
  z : A.Point → Z → S.F
  x : A.Point → Fin r → ι → S.F
  shared : ∀ i, z A.origin i = U.z i ^ e
  initial : ∀ j i, x A.origin j i = U.x j i ^ e
  B : A.Point → Z → S.α →₀ ℕ
  pole : ∀ y i, U.C.bounded (B y i) (z y i)
  cost : ∀ y i, degree (B y i) = e * degree (U.B i)
  baseRead : ∀ i, Readings U.T (fun y => z y i) (P.base i)
  siteRead : ∀ j i, Readings U.T (fun y => x y j i) (P.site j i)
  boundary : A.Point → Fin U.u → S.α →₀ ℕ
  component : ∀ i, Cartier U.T (e • U.boundary i) (fun y => boundary y i)
  bounded : ∀ y j i, U.C.bounded (combine (U.mult j i) (boundary y)) (x y j i)
  generic : Generic A (fun y => Sum.elim (z y) (fun a : Fin r × ι => x y a.1 a.2))

namespace Universal

variable (M : Universal P)

def samples (j : Fin r) : Samples U.T (fun i => e • U.H j i) (fun y => M.x y j) :=
  ⟨P.site j,P.avoids j,M.siteRead j⟩

structure Pull (M : Universal P) (D : S.α →₀ ℕ) where
  E : M.A.Point → S.α →₀ ℕ
  common : Cartier U.T (e • D) E

def empty : M.Pull 0 where
  E _ := 0
  common := {
    initial := (smul_zero e).symm
    cost := fun _ => by rw [smul_zero]
    eqn := fun i => False.elim (by
      have h := marked_pos (e • (0 : S.α →₀ ℕ)) i
      simp at h) }

end Universal

end BoxMoments.MapSpaces
