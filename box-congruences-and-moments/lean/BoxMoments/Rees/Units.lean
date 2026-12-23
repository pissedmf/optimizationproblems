module

public import BoxMoments.Rees.Normal

/-!
# Returning to unrestricted constant coefficients

The normalization changes the common divisor of the two entries by
a unit. The entries themselves and their homogeneous evaluation can
therefore be left unchanged.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Rees

open Divisors Pairing.Local.Ratio

variable {R : Type*} [CommRing R] {m n b c d : ℕ} {F G : R[X]} {x y u v w : R}

def High (u : R) (F : R[X]) := ∀ i, 0 < i → u ∣ F.coeff i

theorem scaled_levels {r : R} (hr : F.coeff 0 * r = 1) (h : High u F) : Levels u (C r*F) := by
  refine ⟨by rw [coeff_C_mul,mul_comm,hr],fun i hi => ?_⟩
  rw [coeff_C_mul]
  exact dvd_mul_of_dvd_right (h i hi) _

structure Raw (m n b c : ℕ) (F G : R[X]) (x y u v w : R) : Prop where
  left : F.natDegree ≤ m
  right : G.natDegree ≤ n
  unitF : IsUnit (F.coeff 0)
  unitG : IsUnit (G.coeff 0)
  highF : High u F
  highG : High u G
  highFG : High v (F*G)
  eqF : (topPair m n b c F G).1 = w*x
  eqG : (topPair m n b c F G).2 = w*y

theorem Raw.scaled (h : Raw m n b c F G x y u v w) {r s : R}
    (hr : F.coeff 0 * r = 1) (hs : G.coeff 0 * s = 1) :
    Scaled m n b c (C r*F) (C s*G) x y u v (w*(r^b*s^c)) := by
  refine ⟨(natDegree_C_mul_le _ _).trans h.left,(natDegree_C_mul_le _ _).trans h.right,
    scaled_levels hr h.highF,scaled_levels hs h.highG,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,← C_mul]
    exact scaled_levels (by rw [mul_coeff_zero,mul_mul_mul_comm,hr,hs,one_mul]) h.highFG
  · rw [coeff_C_mul,mul_pow,mul_right_comm w,← h.eqF,topPair]
    have ht : G.coeff 0 ^ c * s ^ c = 1 := by rw [← mul_pow,hs,one_pow]
    linear_combination -r^b * (F.coeff m)^b * ht
  · rw [coeff_C_mul,mul_pow,mul_right_comm w,← h.eqG,topPair]
    have ht : F.coeff 0 ^ b * r ^ b = 1 := by rw [← mul_pow,hr,one_pow]
    linear_combination -s^c * (G.coeff n)^c * ht

theorem rescale {z t : R} {a : ℕ → R} (h : Equation z t n a) (r : R) :
    Equation (r*z) t n (fun i => r^(n-i)*a i) := by
  unfold Equation at h ⊢
  rw [mul_pow,h,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : r^n = r^(n-i)*r^i := by rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]
  rw [he,mul_pow]
  ring

theorem Raw.monic [IsDomain R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    (h : Raw m n b c F G x y u v w)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (ht : u*v ≠ 0) :
    ∃ (P : ℤ[X]) (Δ : ℕ), P.coeff 0 ≠ 0 ∧ 0 < Δ ∧ Bezout P Δ ∧
      ∃ N : ℕ, 0 < N ∧ ∃ a : ℕ → R, Equation (target m n F G x y P) (u*v) N a := by
  obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp h.unitF
  obtain ⟨s,hs⟩ := isUnit_iff_dvd_one.mp h.unitG
  obtain ⟨P,Δ,h0,hΔ,he,N,hN,a,ha⟩ := (h.scaled hr.symm hs.symm).monic hd hb hc ht
  have hz := rescale ha (F.coeff 0 * G.coeff 0)
  have hx : F.coeff 0 * G.coeff 0 * target m n (C r*F) (C s*G) x y P =
      target m n F G x y P := by
    rw [target,coeff_C_mul,coeff_C_mul,target]
    rw [mul_mul_mul_comm r,mul_assoc (r*s),← mul_assoc,
      mul_mul_mul_comm (F.coeff 0),← hr,← hs]
    ring
  rw [hx] at hz
  exact ⟨P,Δ,h0,hΔ,he,N,hN,_,hz⟩

end BoxMoments.Rees
