module

public import BoxMoments.Divisors.Samples

/-!
# Unconditional arithmetic certificates in every positive bidegree

The two possible orderings are covered by interchanging the polynomials.
No resolution or geometric counting theorem enters the argument.
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments.Pairing.Local BoxMoments.Pairing.Local.Ratio

namespace BoxMoments.Divisors

theorem norm_test {p : ℕ} [Fact p.Prime] {z : ℤ} {j : ℕ} :
    (p:ℤ)^j ∣ z ↔ padicNorm p z ≤ padicNorm p ((p:ℚ)^j) := by
  rw [← Int.natCast_pow,padicNorm.dvd_iff_norm_le,norm_power,
    padicNorm.padicNorm_p_of_prime,zpow_neg,zpow_natCast,inv_pow]

variable {m n b c : ℕ}

theorem Sample.hom_eval_rat (a : Sample m n b c) (P : ℤ[X]) :
    (↑(hom P a.left a.right : ℤ) : ℚ) =
      (P.map (Int.castRingHom ℚ)).eval a.ratio * (a.right:ℚ)^P.natDegree := by
  rw [hom_cast,← hom_eval,ratio,div_mul_cancel₀ _ a.right_ne]

theorem Sample.divides (a : Sample m n b c) {P : ℤ[X]} {D : ℕ}
    (h : padicNorm a.p (D * (value m n (Sample.first m n b c) (Sample.second m n b c)
      Sample.ratio P a / (a.u*a.v))) ≤ 1) :
    (a.p:ℤ)^(a.i+a.j + min (a.f*b) (a.g*c) * P.natDegree) ∣
      D * a.F.leadingCoeff * a.G.leadingCoeff * hom P a.left a.right := by
  rw [value_at,first_coeff,second_coeff,padicNorm.mul,padicNorm.div,
    padicNorm.mul,padicNorm.mul,norm_of_unit a.h.unitF,norm_of_unit a.h.unitG,
    ← mul_div_assoc] at h
  have hp : 0 < padicNorm a.p (a.u*a.v) := lt_of_le_of_ne (padicNorm.nonneg _)
    (padicNorm.ne_zero (mul_ne_zero a.u_ne a.v_ne)).symm
  replace h := (div_le_one hp).mp h
  rw [norm_test,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    hom_eval_rat,min_eq_right a.side,pow_add,pow_mul,pow_add]
  rw [padicNorm.mul,padicNorm.mul,padicNorm.mul,padicNorm.mul,padicNorm.mul,
    norm_power a.p (a.right:ℚ),right_norm,← norm_power]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (padicNorm.nonneg _))
  exact le_of_eq (by ring)

theorem certificates : Certificates := by
  intro m n hm hn
  let d := Nat.gcd n m
  let b := n/d
  let c := m/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hb : d*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hc : d*c = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨P,Δ,D,hp,hΔ,hD,he,hr⟩ := (Sample.family m n b c).result hd hb hc
  refine ⟨⟨P,Δ,D,hΔ,hD,hp,he,?_⟩⟩
  intro p f g i j hpr F G h hg
  let a : Sample m n b c := ⟨p,hpr,f,g,i,j,F,G,h,hg⟩
  exact a.divides (hr a)

theorem leading : LeadingBound := leading_bound certificates

end BoxMoments.Divisors
