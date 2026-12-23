module

public import BoxMoments.Rees.Equation

/-!
# Integral dependence in all positive bidegrees

The equation lives over the integer ring of independent coefficients.
In particular the polynomial and the two integer constants are chosen
before the prime or any of the coefficients is specialized.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Rees

open Pairing.Local.Ratio

theorem degree (s : Bool) (m : ℕ) : (genericPoly s m).natDegree ≤ m := by
  unfold genericPoly
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem constant (s : Bool) (m : ℕ) : (genericPoly s m).coeff 0 ≠ 0 := by
  rw [genericPoly,finsetSum_coeff,sum_eq_single 0]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    exact MvPolynomial.X_ne_zero _
  · exact fun i _ hi => by rw [coeff_C_mul_X_pow,ite_eq_right hi.symm]
  · simp

/-- The integral identity of §10.8, including the nonvanishing constant
coefficient and the integer Bézout identity. -/
theorem identity {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) :
    ∃ (P : ℤ[X]) (Δ L e : ℕ), 0 < Δ ∧ 0 < L ∧
      P.coeff 0 ≠ 0 ∧ Bezout P Δ ∧ Identity m n P L e := by
  let K := FractionRing CoeffRing
  let F := genericPoly false m
  let G := genericPoly true n
  let d := Nat.gcd n m
  let b := n / d
  let c := m / d
  have hi := IsFractionRing.injective CoeffRing K
  have ha : algebraMap CoeffRing K (F.coeff 0 * G.coeff 0) ≠ 0 :=
    (map_ne_zero_iff _ hi).mpr (mul_ne_zero (constant _ _) (constant _ _))
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n hm
  have hb : d*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hc : d*c = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨P,Δ,hP,hΔ,hB,N,hN,a,hs,he⟩ := equation (degree false m) (degree true n) ha hd hb hc
  obtain ⟨L,e,hL,hz⟩ := Filtration.recover hi hN hs he
  refine ⟨P,Δ,L,e,hΔ,hL,hP,hB,?_⟩
  let B := book m n b c F G
  have h : B.den L e * target m n F G (topPair m n b c F G).1 (topPair m n b c F G).2 P =
      element m n b c L e P F G := by
    unfold B Filtration.den book target element
    dsimp
    ring
  rw [h] at hz
  exact hz

theorem higher : Higher := fun _ _ hm hn => identity (by omega) (by omega)

theorem certificates : Certificates := all_certificates higher

end BoxMoments.Rees
