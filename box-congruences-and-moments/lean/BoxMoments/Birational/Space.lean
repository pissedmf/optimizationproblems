module

public import BoxMoments.Birational.Spread
public import BoxMoments.Discrepancy.Poles

/-!
# Smooth-centre opens in affine space

Fix any list of equations over the integers. All Jacobian charts use
the given list as normal parameters, in the order of its indices. Here
the allowed residue classes are defined using the integral chart itself.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Birational

open Geometry Incidence

variable {σ : Type} [Fintype σ] {n : ℕ} {Y : FixedPair}

abbrev Equations (σ : Type) (n : ℕ) := Fin (n+1) → MvPolynomial σ ℤ

def values (F : Equations σ n) (z : σ → ℤ) := fun i => eval z (F i)

def enters (F : Equations σ n) (p : ℕ) (z : σ → ℤ) : Prop :=
  ∃ e : Fin (n+1) ↪ σ,
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card σ - Nat.card (Fin (n+1))) ℤ
      (Incidence.chart F e) ∧
    ∃ g : Incidence.chart F e →+* ZMod p,
      g.comp (projection F e) = (Int.castRingHom (ZMod p)).comp (eval z)

def free (σ : Type) : Presentation (MvPolynomial σ ℚ) σ :=
  ⟨RingHom.id _,Function.surjective_id⟩

abbrev Space (Y : FixedPair) (σ : Type) := Chart Y (MvPolynomial σ ℚ)

namespace Space

def specialize (z : σ → ℤ) := eval (fun i => (z i:ℚ))

variable (U : Space Y σ)

def domain := {z : σ → ℤ | specialize z U.d ≠ 0}

def lift (z : U.domain) : U.Point := ⟨specialize z.val,z.property⟩

omit [Fintype σ] in
theorem represents (z : U.domain) : (free σ).Represents (U.lift z).val z.val := by
  intro i
  change specialize z.val (X i) = _
  rw [specialize,eval_X]

def lifted (z : U.domain) := Chart.point U (U.lift z)

omit [Fintype σ] in
theorem aff (z : U.domain) (i : σ) : (U.lift z).val (X i) = z.val i := U.represents z i

end Space

end BoxMoments.Birational
