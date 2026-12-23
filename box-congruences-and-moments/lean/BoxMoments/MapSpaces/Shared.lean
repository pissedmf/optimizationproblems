module

public import BoxMoments.MapSpaces.Conditions

/-!
# The common divisor on a moving tuple

When an evaluation has a zero divisor above the common pullback,
its order at every point of the original support is at least the
amplified multiplicity. A zero multiplicity imposes no constraint.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces

open Deformations Poles Curve Dimension

variable {Z ι : Type*} {S : Source} {r e : ℕ}
    {U : Original S Z ι r} {P : Selection U e}

def zeros {k F α : Type*} [Field k] [Field F] [Algebra k F]
    (C : Curve k F α) (f : F) (p : α) := ((C.place p).ord f).toNat

namespace Original

variable (U)

def basis (j : Fin r) : Frame U.C (U.H j) := by
  letI := U.infinite
  exact frame U.T _

def lifted (e : ℕ) (j : Fin r) : Frame U.C (fun i => e • U.H j i) := by
  letI := U.infinite
  exact frame U.T _

theorem original (j i) :
    value (U.basis j).b ((U.basis j).vector (U.x j)) i = U.x j i :=
  (U.basis j).value_eq (U.bounded j) i

theorem powered (he : 0 < e) (j i) :
    value (U.lifted e j).b ((U.lifted e j).vector (fun l => U.x j l ^ e)) i =
      U.x j i ^ e :=
  (U.lifted e j).value_eq (fun l => U.powers (U.bounded j l) he) i

end Original

variable [Fintype Z] {M : Universal P} {D : S.α →₀ ℕ}

namespace Universal.Pull

variable (B : M.Pull D)

theorem vanishes (he : 0 < e) (y : M.A.Point) (hy : B.cut.Meets y)
    (f : S.F) (hz : ∀ p, B.E y p ≤ zeros U.C f p) (i) :
    (U.C.place (marks D i)).atLeast (e * D (marks D i)) f := by
  have h := hz (marks D i)
  rw [B.common_eq y hy,smul_apply,smul_eq_mul,zeros] at h
  have hp := Nat.mul_pos he (marked_pos D i)
  apply (U.C.place (marks D i)).atLeast_iff.mpr
  exact .inr (by omega)

theorem on_site (y : M.A.Point) (hy : B.cut.Meets y) (j) :
    value (U.lifted e j).b ((U.lifted e j).vector (M.x y j)) = M.x y j :=
  funext ((U.lifted e j).value_eq (B.bounded y hy j))

theorem initial (M : Universal P) (j) :
    M.x M.A.origin j = fun i => U.x j i ^ e :=
  funext (M.initial j)

end Universal.Pull

end BoxMoments.MapSpaces
