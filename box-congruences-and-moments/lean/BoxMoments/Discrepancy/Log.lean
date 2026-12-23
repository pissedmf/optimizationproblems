module

public import BoxMoments.Discrepancy.Derivative
public import BoxMoments.Incidence.Blowup

/-!
# Local logarithmic discrepancy in Lemma 4.3

At a prime upstairs write every local equation in the boundary
as a unit times a power of the parameter. Pull back ordinary and
logarithmic differentials and take their determinant. The ordinary
blowup calculation is the second part of the conclusion.
-/

@[expose] public section

noncomputable section

open Matrix

namespace BoxMoments.Discrepancy

inductive Factor (R : Type*) [CommRing R]
  | ordinary (x : R)
  | log (m : ℕ) (u : Rˣ)

variable {k R K I : Type*} [CommRing k] [CommRing R] [Algebra k R] [Field K]

def order : Factor R → ℕ
  | .ordinary _ => 0
  | .log m _ => m

def part (D : Derivation k R R) : Factor R → R
  | .ordinary x => D x
  | .log _ u => (↑u⁻¹:R) * D u

def pull (φ : R →+* K) (D : Derivation k R R) (t : R) : Factor R → K
  | .ordinary x => φ (D x)
  | .log m u => φ (D (t^m * (u:R))) / φ (t^m * (u:R))

variable (φ : R →+* K) (D : I → Derivation k R R) (t : R) (f : I → Factor R)

def jac : Matrix I I K := Matrix.of fun i j => pull φ (D j) t (f i)

def regularPart : Matrix I I R := Matrix.of fun i j => part (D j) (f i)

theorem decompose (ht : φ t ≠ 0) :
    jac φ D t f = polar φ (regularPart D f) (fun i => order (f i)) (fun j => D j t) t := by
  ext i j
  change pull φ (D j) t (f i) =
    φ (part (D j) (f i)) + φ ((order (f i)):R) / φ t * φ (D j t)
  cases f i with
  | ordinary x => simp [pull,part,order]
  | log m u => exact log_unit φ (D j) t ht m u

variable [DecidableEq I] [Fintype I]

theorem at_boundary (ht : φ t ≠ 0) :
    ∃ a : R, φ t * (jac φ D t f).det = φ a := by
  rw [decompose φ D t f ht]
  exact ⟨_,clear _ _ _ _ _ ht⟩

theorem away (ht : φ t ≠ 0) (h : ∀ i, order (f i) = 0) :
    ∃ a : R, (jac φ D t f).det = φ a := by
  rw [decompose φ D t f ht]
  exact ⟨_,regular _ _ _ _ _ (by simp [h])⟩

open Incidence.Blowup in
theorem discrepancy (ht : φ t ≠ 0) (n : ℕ) :
    (∃ a : R, φ t * (jac φ D t f).det = φ a) ∧
    ((∀ i, order (f i) = 0) → ∃ a : R, (jac φ D t f).det = φ a) ∧
    (Incidence.Blowup.jac n).det = MvPolynomial.X 0 ^ n :=
  ⟨at_boundary φ D t f ht,away φ D t f ht,determinant n⟩

end BoxMoments.Discrepancy
