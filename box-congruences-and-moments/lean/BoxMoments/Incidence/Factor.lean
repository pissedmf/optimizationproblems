module

public import BoxMoments.Incidence.Chart

/-!
# Factoring a point through a Jacobian chart
-/

@[expose] public section

noncomputable section

open Algebra MvPolynomial

namespace BoxMoments.Incidence

variable {ι κ A : Type*} [Fintype κ] [DecidableEq κ] [CommRing A]
  {f : κ → MvPolynomial ι ℤ} {φ : MvPolynomial ι ℤ →+* A}

def minor (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) : Matrix κ κ (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (e i) (f j)

theorem jacobian (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) :
    (presentation f e).jacobian = Ideal.Quotient.mk _ (minor f e).det := by
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have he : (presentation f e).jacobiMatrix = minor f e := by
    ext i j : 1
    exact PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ _ _
  rw [he]
  rfl

def projection (f : κ → MvPolynomial ι ℤ) (e : κ ↪ ι) :
    MvPolynomial ι ℤ →+* chart f e :=
  (algebraMap (quotient f) (chart f e)).comp (Ideal.Quotient.mk _)

theorem factor (h : ∀ j, φ (f j) = 0) (e : κ ↪ ι)
    (hu : IsUnit (φ (minor f e).det)) :
    ∃ g : chart f e →+* A, g.comp (projection f e) = φ := by
  have ht : Ideal.span (Set.range f) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact RingHom.mem_ker.mpr (h j)
  let ψ : quotient f →+* A := Ideal.Quotient.lift _ φ fun _ hx => RingHom.mem_ker.mp (ht hx)
  have hv : IsUnit (ψ (presentation f e).jacobian) := by
    rw [jacobian]; exact hu
  refine ⟨IsLocalization.Away.lift _ hv,RingHom.ext (fun x => ?_)⟩
  rw [projection,RingHom.comp_apply,RingHom.comp_apply,IsLocalization.Away.lift_eq]
  rfl

end BoxMoments.Incidence
