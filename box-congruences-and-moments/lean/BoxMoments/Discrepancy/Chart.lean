module

public import BoxMoments.Discrepancy.Prime

/-!
# Relative logarithmic volume in local coordinates

The ratio J uses a logarithmic generator upstairs. In ordinary coordinates
at a boundary component this contributes the extra factor t. At a prime
of the exceptional divisor on the prescribed open the normal coordinates
are those of the ordinary blowup, up to a unit and étale parameters.
The integer n is one less than the codimension of the centre.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Discrepancy

open Incidence

inductive Chart (P : Prime) (n : ℕ) : Bool → P.K → Prop
  | ordinary (a : Blowup.Ring n →+* P.K) (h : a (MvPolynomial.X 0) = P.φ P.t)
      (u : P.Rˣ) : Chart P n true (P.φ u * a (Blowup.jac n).det)
  | logarithmic {m : ℕ} (D : Fin m → Derivation ℚ P.R P.R)
      (f : Fin m → Factor P.R) (u : P.Rˣ) :
      Chart P n false (P.φ u * (P.φ P.t * (jac P.φ D P.t f).det))
  | interior {m : ℕ} (D : Fin m → Derivation ℚ P.R P.R)
      (f : Fin m → Factor P.R) (h : ∀ i, order (f i) = 0) (u : P.Rˣ) :
      Chart P n false (P.φ u * (jac P.φ D P.t f).det)

variable {P : Prime} {n : ℕ} {b : Bool} {J : P.K}

def multiplicity (b : Bool) : ℤ := if b then 1 else 0

theorem Chart.bound (h : Chart P n b J) :
    ↑((n:ℤ) * multiplicity b) ≤ P.v J := by
  cases h with
  | ordinary a h u => rw [P.ordinary _ _ h]; simp [multiplicity]
  | logarithmic D f u =>
    obtain ⟨x,hx⟩ := at_boundary P.φ D P.t f P.nonzero
    rw [P.times_unit,hx]
    simpa [multiplicity] using P.regular x
  | interior D f h u =>
    obtain ⟨x,hx⟩ := away P.φ D P.t f P.nonzero h
    rw [P.times_unit,hx]
    simpa [multiplicity] using P.regular x

theorem Chart.value (h : Chart P n true J) : P.v J = ↑(n:ℤ) := by
  cases h with
  | ordinary a h u => exact P.ordinary _ _ h _

/-- The coefficient of the relative divisor is read from a rational
logarithmic volume form. It need not be supplied as an effective class. -/
theorem Chart.coefficient (h : Chart P n b J) (c : ℤ) (hc : P.v J = ↑c) :
    (n:ℤ) * multiplicity b ≤ c := by
  have he := h.bound
  rwa [hc,WithTop.coe_le_coe] at he

end BoxMoments.Discrepancy
