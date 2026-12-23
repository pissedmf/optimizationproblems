module

public import BoxMoments.MapSpaces.Basis
public import BoxMoments.Deformations.Conditions

/-!
# Regular functions on an affine chart of maps

Use polynomial representatives on one affine open. Functions are only
evaluated on actual maps. This keeps the deformation conditions
separate from arbitrary values outside the affine variety.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces

structure Affine (k : Type*) [Field k] where
  m : ℕ
  I : Ideal (MvPolynomial (Fin m) k)
  x : Fin m → k
  through : x ∈ zeroLocus k I

namespace Affine

variable {k : Type*} [Field k] (A : Affine k)

abbrev Point := ↥(zeroLocus k A.I)

def origin : A.Point := ⟨A.x,A.through⟩

def Regular (f : A.Point → k) : Prop :=
  ∃ p : MvPolynomial (Fin A.m) k, ∀ z : A.Point, eval z.val p = f z

theorem constant (a : k) : A.Regular (fun _ => a) := ⟨C a,fun _ => eval_C a⟩

variable {A} {f g : A.Point → k}

theorem Regular.sub (hf : A.Regular f) (hg : A.Regular g) :
    A.Regular (fun z => f z - g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun z => by rw [map_sub,hp,hq]⟩

structure Equations (A : Affine k) (n : ℕ) where
  fn : Fin n → A.Point → k
  reg : ∀ i, A.Regular (fn i)
  through : ∀ i, fn i A.origin = 0

namespace Equations

variable {n : ℕ} (E : Equations A n)

def polynomials (i : Fin n) := (E.reg i).choose

theorem represents (z : A.Point) (i) : eval z.val (E.polynomials i) = E.fn i z :=
  (E.reg i).choose_spec z

theorem at_origin (i) : eval A.x (E.polynomials i) = 0 :=
  (E.represents A.origin i).trans (E.through i)

def Holds (z : A.Point) : Prop := ∀ i, E.fn i z = 0

theorem holds (z : A.Point) (h : ∀ i, eval z.val (E.polynomials i) = 0) : E.Holds z :=
  fun i => (E.represents z i).symm.trans (h i)

end Equations

end Affine

end BoxMoments.MapSpaces
