module

public import BoxMoments.Polynomial.Clearing

/-!
# Subtracting the value at infinity

Represent a nonconstant rational function regular at infinity by two
polynomials with numerator degree at most the denominator degree. Nonzero
constant multiples of the denominator would yield constant functions, and
the zero multiple is excluded as well.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Fraction

variable {F : Type*} [Field F] (P Q : F[X])

def atInfinity := P.coeff Q.natDegree / Q.leadingCoeff

def proper := (P - Q * C (atInfinity P Q)) * C Q.leadingCoeff⁻¹

def denominator := Q * C Q.leadingCoeff⁻¹

theorem normalized (hq : Q ≠ 0) :
    (denominator Q).coeff Q.natDegree = 1 := by
  rw [denominator, coeff_mul_C, coeff_natDegree, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq)]

theorem nonzero (hq : Q ≠ 0) (hn : ∀ c, P ≠ Q * C c) :
    proper P Q ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hn _))
  (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)))

theorem below (hq : Q ≠ 0) (hn : ∀ c, P ≠ Q * C c) (h : P.natDegree ≤ Q.natDegree) :
    (proper P Q).natDegree < Q.natDegree := by
  have hl := leadingCoeff_ne_zero.mpr hq
  have he : (proper P Q).coeff Q.natDegree = 0 := by
    rw [proper, coeff_mul_C, coeff_sub, coeff_mul_C, coeff_natDegree, atInfinity,
      mul_div_cancel₀ _ hl, sub_self, zero_mul]
  apply lt_of_le_of_ne ((natDegree_mul_C_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le h (natDegree_mul_C_le _ _))))
  intro heq
  change (proper P Q).natDegree = Q.natDegree at heq
  rw [← heq, coeff_natDegree] at he
  exact leadingCoeff_ne_zero.mpr (nonzero P Q hq hn) he

omit P in
theorem regular (hq : Q ≠ 0) (x : F) (hu : Q.eval x ≠ 0) :
    (denominator Q).eval x ≠ 0 := by
  rw [denominator, eval_mul, eval_C]
  exact mul_ne_zero hu (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))

theorem recover (hq : Q ≠ 0) (x : F) (hu : Q.eval x ≠ 0) :
    P.eval x / Q.eval x =
      (proper P Q).eval x * ((denominator Q).eval x)⁻¹ + atInfinity P Q := by
  have hl := leadingCoeff_ne_zero.mpr hq
  simp only [proper,denominator,eval_mul,eval_sub,eval_C]
  field_simp
  ring

variable {ι : Type*} {p : ℕ} [Fact p.Prime]

/-- Nonconstant fractions regular at infinity. Coprimality is unnecessary
when the support excludes all zeros of the presented denominator. -/
structure Data {ι : Type*} (p : ℕ) [Fact p.Prime] (d : ι → ℕ) where
  P : ι → (ZMod p)[X]
  Q : ι → (ZMod p)[X]
  nz : ∀ i, Q i ≠ 0
  nonconstant : ∀ i c, P i ≠ Q i * C c
  regularInf : ∀ i, (P i).natDegree ≤ (Q i).natDegree
  bound : ∀ i, (Q i).natDegree ≤ d i

namespace Data

variable {d : ι → ℕ} (f : Data p d)

def eval (i : ι) (x : ℤ) := (f.P i).eval (x : ZMod p) / (f.Q i).eval (x : ZMod p)

def normalize : RationalData p (fun i => (f.Q i).natDegree) where
  P i := proper (f.P i) (f.Q i)
  Q i := denominator (f.Q i)
  small i := below _ _ (f.nz i) (f.nonconstant i) (f.regularInf i)
  bound i := natDegree_mul_C_le (f.Q i) _
  monic i := normalized _ (f.nz i)

theorem shift (i : ι) (x : ℤ) (hu : (f.Q i).eval (x : ZMod p) ≠ 0) :
    f.eval i x = f.normalize.phase (fun _ => 1) i x + atInfinity (f.P i) (f.Q i) := by
  simpa only [eval, RationalData.phase, normalize, one_mul] using
    recover _ _ (f.nz i) (x : ZMod p) hu

end Data

end BoxMoments.Fraction
