module

public import BoxMoments.MapSpaces.Affine

/-!
# Fixing a map to the projective line

Take the affine coordinate of the universal map at finitely many
marks. These evaluations are regular on a common chart containing
the distinguished map. Subtraction of its values gives the equations.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces

open Poles Curve

variable {k F α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {T : Uniformizers C} {A : Affine k} {n d : ℕ}

structure Readings (T : Uniformizers C) (X : A.Point → F) (q : Fin n ↪ α) where
  regular : ∀ i z, (C.place (q i)).atLeast 0 (X z)
  algebraic : ∀ i, A.Regular fun z =>
    Taylor.residue (T (q i)) ⟨X z,regular i z⟩

namespace Readings

variable {X : A.Point → F} {q : Fin n ↪ α} (R : Readings T X q)

def fn (i : Fin n) (z : A.Point) :=
  Taylor.residue (T (q i)) ⟨X z,R.regular i z⟩

def equations : A.Equations n where
  fn i z := R.fn i z - R.fn i A.origin
  reg i := (R.algebraic i).sub (A.constant _)
  through _ := sub_self _

theorem agrees (z : A.Point) (hz : R.equations.Holds z) (i : Fin n) :
    (C.place (q i)).atLeast 1 (X z - X A.origin) := by
  let a : localRing (C.place (q i)) := ⟨X z,R.regular i z⟩
  let b : localRing (C.place (q i)) := ⟨X A.origin,R.regular i A.origin⟩
  apply (Taylor.zero_iff (T (q i)) (a-b)).mp
  rw [map_sub]
  exact hz i

theorem locks {q : Fin (2*d+1) ↪ α} (R : Readings T X q)
    (H : A.Point → α →₀ ℕ) (h : ∀ z, C.bounded (H z) (X z))
    (cost : ∀ z, degree (H z) = d) (z : A.Point) (hz : R.equations.Holds z) :
    X z = X A.origin :=
  equal_maps q (h z) (h A.origin) (cost z) (cost _) (R.agrees z hz)

end Readings

end BoxMoments.MapSpaces
