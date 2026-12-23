module

public import BoxMoments.Discrepancy.Log
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Orders at a prime divisor

Work in the local ring at the prime and measure orders in its function
field. Only regularity and normalization of the uniformizer are needed.
Units from changing either of the two volume forms can be discarded.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Discrepancy

structure Prime where
  R : Type
  K : Type
  [ring : CommRing R]
  [alg : Algebra ℚ R]
  [field : Field K]
  φ : R →+* K
  t : R
  v : AddValuation K (WithTop ℤ)
  regular : ∀ x, 0 ≤ v (φ x)
  parameter : v (φ t) = 1

attribute [instance] Prime.ring Prime.alg Prime.field

namespace Prime

variable (P : Prime)

theorem nonzero : P.φ P.t ≠ 0 := by
  intro h
  have hh := P.parameter
  rw [h,AddValuation.map_zero] at hh
  exact WithTop.coe_ne_top (a := (1:ℤ)) hh.symm

theorem unit (u : P.Rˣ) : P.v (P.φ u) = 0 := by
  have h := P.v.map_mul (P.φ u) (P.φ (↑u⁻¹ : P.R))
  rw [← map_mul,Units.mul_inv,map_one,AddValuation.map_one] at h
  exact le_antisymm (h ▸ le_add_of_nonneg_right (P.regular _)) (P.regular _)

theorem times_unit (u : P.Rˣ) (x : P.K) : P.v (P.φ u * x) = P.v x := by
  rw [AddValuation.map_mul,P.unit,zero_add]

theorem parameter_pow (n : ℕ) : P.v (P.φ P.t ^ n) = ↑(n:ℤ) := by
  rw [AddValuation.map_pow,P.parameter,← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]

theorem monomial (n : ℕ) (u : P.Rˣ) : P.v (P.φ (P.t ^ n * (u:P.R))) = ↑(n:ℤ) := by
  rw [map_mul,map_pow,AddValuation.map_mul,P.unit,add_zero,P.parameter_pow]

theorem ordinary (n : ℕ) (a : Incidence.Blowup.Ring n →+* P.K)
    (h : a (MvPolynomial.X 0) = P.φ P.t) (u : P.Rˣ) :
    P.v (P.φ u * a (Incidence.Blowup.jac n).det) = ↑(n:ℤ) := by
  rw [Incidence.Blowup.determinant,map_pow,h,P.times_unit,P.parameter_pow]

end Prime

end BoxMoments.Discrepancy
