module

public import BoxMoments.Discrepancy.Chart

/-!
# The logarithmic canonical divisor of a product of projective lines

At infinity use w = 1/x. In a logarithmic frame the coefficient of dx is
-1/w. At a prime upstairs the zero of w may have arbitrary multiplicity.
Taking products gives the negative of the sum of the pulled back poles.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Discrepancy

theorem infinity {K : Type*} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) (w : K) :
    D w⁻¹ = -w⁻¹ * (D w / w) := by
  rw [D.leibniz_inv,smul_eq_mul,div_eq_mul_inv]
  ring

inductive Pole (P : Prime)
  | affine
  | infinity (m : ℕ) (u : P.Rˣ)

namespace Pole

variable {P : Prime} {I : Type*}

def degree : Pole P → ℤ
  | .affine => 0
  | .infinity m _ => m

def multiplier : Pole P → P.K
  | .affine => 1
  | .infinity m u => -(P.φ (P.t ^ m * (u : P.R)))⁻¹

theorem cancel (a : Pole P) : P.v a.multiplier + ↑a.degree = 0 := by
  cases a with
  | affine => rw [multiplier,degree,AddValuation.map_one,WithTop.coe_zero,add_zero]
  | infinity m u =>
    have h := P.monomial m u
    have hn : P.φ (P.t ^ m * (u:P.R)) ≠ 0 := by
      intro he
      rw [he,AddValuation.map_zero] at h
      exact WithTop.coe_ne_top h.symm
    rw [multiplier,degree,AddValuation.map_neg,← h,← AddValuation.map_mul,
      inv_mul_cancel₀ hn,AddValuation.map_one]

theorem volume (a : I → Pole P) (s : Finset I) :
    P.v (∏ i ∈ s, (a i).multiplier) + ↑(∑ i ∈ s, (a i).degree) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,WithTop.coe_add,AddValuation.map_mul,add_add_add_comm,
      (a i).cancel,ih,add_zero]

/-- Compute the coefficient of K+D using the rational top form
obtained from the affine coordinate differentials. -/
theorem canonical [Fintype I] (a : I → Pole P) {n : ℕ} {b : Bool} {J : P.K}
    (h : Chart P n b J) (c : ℤ) (hc : P.v (J * ∏ i, (a i).multiplier) = ↑c) :
    -(∑ i, (a i).degree) + (n:ℤ) * multiplicity b ≤ c := by
  have hh : P.v J = ↑(c + ∑ i, (a i).degree) := by
    rw [WithTop.coe_add,← hc,AddValuation.map_mul,add_assoc,volume,add_zero]
  have he := h.coefficient _ hh
  omega

end Pole

end BoxMoments.Discrepancy
