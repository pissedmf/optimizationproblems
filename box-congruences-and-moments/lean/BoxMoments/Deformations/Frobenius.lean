module

public import BoxMoments.Poles.Problem

/-!
# Multiplicities and supports under powers of Frobenius

The base and curve coefficients are taken over a finite field of size
p^b. An iterate of its Frobenius raises their images to the corresponding
power. This calculation also handles the truncation of an infinite zero
order to the multiplicity of the contact divisor.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Deformations

open Poles

variable {F k α : Type*} [Field k] [Field F] [Algebra k F]
    {e p b : ℕ}

theorem powers (hp : p.Prime) (hb : 0 < b) {P : ℕ → Prop}
    (h : ∀ n : ℕ, P (p^(b*n))) : ∃ᶠ e in atTop, P e := by
  have hq : 1 < p^b := one_lt_pow₀ hp.one_lt hb.ne'
  apply (tendsto_pow_atTop_atTop_of_one_lt hq).frequently
  exact Frequently.of_forall fun n => by rw [← pow_mul]; exact h n

theorem support (he : 0 < e) (B : α →₀ ℕ) : (e • B).support = B.support := by
  classical
  ext p
  simp only [Finsupp.mem_support_iff,smul_apply,smul_eq_mul,mul_ne_zero_iff]
  exact and_iff_right he.ne'

theorem degree (he : 0 < e) (B : α →₀ ℕ) : Curve.degree (e • B) = e * Curve.degree B := by
  simp only [Curve.degree,support he,smul_apply,smul_eq_mul,mul_sum]

theorem positive_part (e : ℕ) (z : ℤ) : ((e:ℤ)*z).toNat = e * z.toNat := by
  by_cases h : 0 ≤ z
  · rw [Int.toNat_mul (by positivity) h,Int.toNat_natCast]
  have hh : (e:ℤ) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rw [Int.toNat_of_nonpos hh,Int.toNat_of_nonpos (by omega : z ≤ 0),mul_zero]

theorem cap (he : 0 < e) (P : Place k F) (x : F) (m : ℕ) :
    P.cap (e*m) (x^e) = e * P.cap m x := by
  classical
  by_cases hx : x = 0
  · rw [hx,zero_pow he.ne']
    simp [Place.cap]
  rw [Place.cap,Place.cap,ite_eq_right (pow_ne_zero _ hx),ite_eq_right hx,P.pow hx,positive_part]
  rcases le_total m (P.ord x).toNat with h|h
  · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left e h)]
  rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left e h)]

theorem after {ι : Type*} [DecidableEq ι] [Fintype ι] [ExpChar F p] (n : ℕ)
    (d : ι → ℕ) (c : Coeff ι F) (x : ι → F) (J : Finset ι) :
    Grid.top d (fun t => (c t)^(p^n)) J (fun i => (x i)^(p^n)) =
      (Grid.top d c J x)^(p^n) := by
  simpa only [iterateFrobenius_def] using
    (Grid.top_map d c J x (iterateFrobenius F p n)).symm

end BoxMoments.Deformations
