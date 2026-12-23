module

public import BoxMoments.Incidence.Integral
public import BoxMoments.Incidence.Blowup
public import BoxMoments.Metrics.Effective
public import BoxMoments.Metrics.Size
public import BoxMoments.Geometry.Fixed

/-!
# Model data on the ordinary incidence chart

A model concerns a fixed universal equation and a fixed number of
sites. Its fields are independent of both the modulus and the error
in the height inequality. The input for the exceptional divisor is
local metric data on the smooth open of the integral presentation.
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial

namespace BoxMoments.Incidence

open Geometry Smooth Asymptotic

variable {d r n : ℕ}

abbrev Input (d r : ℕ) := (Slot d → ℤ) × (Fin r → ℤ × ℤ)

def evals (z : Input d r) (i : Fin r) := read z.1 z.2 (equations d r i)

def affine (P : MvPolynomial (Vars d r) Geo) (z : Input d r) :=
  value P (fun j => z.1 j) (Smooth.point ∘ z.2)

def coordinates (z : Input d r) := coords z.1 z.2

theorem total_eq (z : Input d r) : Metrics.total (coordinates z) = Smooth.total z.1 z.2 := by
  rw [Metrics.total,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [Smooth.total,coordinates,coords,Fin.sum_univ_two,Geometry.hInt,height]

/-- Geometric realization of the resolution and its metric comparisons.
The inverse map to a projective embedding is given by homogeneous
coordinates on the finite affine chart, after clearing denominators. -/
structure Model (pairs : FixedPair → Prop) (d n : ℕ) where
  Y : FixedPair
  allowed : pairs Y
  U : Set (Input d (n+1))
  point : U → Y.datum.Point
  dense : ∀ O : Y.datum.Point → Prop, (∀ᶠ y in Y.datum.generic, O y) →
    ∃ P : MvPolynomial (Vars d (n+1)) Geo, P ≠ 0 ∧
      ∀ z, affine P z ≠ 0 → ∃ h : z ∈ U, O (point ⟨z,h⟩)
  boundary : Finset ℕ
  integral : ∀ z, Y.contacts (point z) ⊆ boundary
  norm : ℕ → U → ℝ
  exceptional : Metrics.Effective norm
  frames : Metrics.Frames norm (fun p z => through p 1 z.val.1 z.val.2)
    (fun z => evals z.val)
  m : ℕ
  image : Fin (m+1) → Ambient d (n+1)
  B : ℝ
  ample : ∀ z, Y.datum.ample (point z) ≤
    Metrics.projective (fun j => eval (coordinates z.val) (image j)) + B
  canonical : ∀ z, -Metrics.total (coordinates z.val) +
    Blowup.order n * exceptional.height z ≤ Y.datum.canonical (point z) + B

def Models (pairs : FixedPair → Prop) (d : ℕ) := ∀ n, 2 ≤ n → Nonempty (Model pairs d n)

end BoxMoments.Incidence
