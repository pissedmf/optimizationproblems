module

public import BoxMoments.Projection.Size

/-!
# The area estimate in the weighted metric

Binet–Cauchy in dimension three and elementary norm comparisons suffice.
The factor six includes both the sum of the row widths and the passage
to a maximum on the complementary minors.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods

def sq (a : Triple) := dot a a

theorem sq_nonneg (a : Triple) : 0 ≤ sq a := by
  unfold sq dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem gram (a b : Triple) :
    sq (cross a b) = sq a * sq b - dot a b ^ 2 := by
  simp only [sq,dot,cross,one,two,three]
  ring

theorem minor_estimate (a b : Triple)
    (ha : |2 * dot a b| ≤ sq a) (hb : |2 * dot a b| ≤ sq b) :
    3*sq a*sq b ≤ 4*sq (cross a b) := by
  have he := mul_le_mul ha hb (abs_nonneg _) (sq_nonneg a)
  rw [← pow_two,sq_abs] at he
  rw [gram]
  linarith

namespace Size

variable (S : Size) {v : Triple}

theorem row (a : Triple) :
    (S.width a:ℤ)^2 ≤ 3*sq (S.stretch a) := by
  have bound (x y z : ℤ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [_root_.sq_nonneg (x-y),_root_.sq_nonneg (x-z),_root_.sq_nonneg (y-z)]
  simp only [width,Nat.cast_add,Nat.cast_mul]
  apply (bound _ _ _).trans
  simp only [mul_pow,Int.natAbs_sq,stretch,sq,dot,one,two,three]
  exact le_of_eq (by ring)

theorem minor (D : Basis v) :
    sq (cross (S.stretch D.a) (S.stretch D.b)) ≤ 3*(S.radius v:ℤ)^2 := by
  have h₁ : (one v).natAbs*(S.Y*S.Z) ≤ S.radius v := le_max_left _ _
  have h₂ : (two v).natAbs*(S.X*S.Z) ≤ S.radius v :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : (three v).natAbs*(S.X*S.Y) ≤ S.radius v :=
    (le_max_right _ _).trans (le_max_right _ _)
  have bound (x : ℤ) (k : ℕ) (h : x.natAbs*k ≤ S.radius v) :
      (x*(k:ℤ)) * (x*k) ≤ (S.radius v:ℤ)^2 := by
    have hh : ((x.natAbs:ℤ)*k)^2 ≤ (S.radius v:ℤ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left h 2
    rwa [mul_pow,Int.natAbs_sq,← mul_pow,pow_two (x * (k:ℤ))] at hh
  rw [cross_stretch,D.normal]
  simp only [sq,dot,one,two,three]
  exact (add_le_add (add_le_add (bound _ _ h₁) (bound _ _ h₂)) (bound _ _ h₃)).trans
    (le_of_eq (by ring))

theorem area (D : Basis v)
    (ha : |2 * dot (S.stretch D.a) (S.stretch D.b)| ≤ sq (S.stretch D.a))
    (hb : |2 * dot (S.stretch D.a) (S.stretch D.b)| ≤ sq (S.stretch D.b)) :
    S.width D.a * S.width D.b ≤ 6 * S.radius v := by
  have hh := minor_estimate _ _ ha hb
  have hm := S.minor D
  have h := mul_le_mul (S.row D.a) (S.row D.b) (_root_.sq_nonneg _)
    (mul_nonneg (by decide) (sq_nonneg _))
  have he : ((S.width D.a:ℤ)*S.width D.b)^2 ≤ (6*(S.radius v:ℤ))^2 := by
    rw [mul_pow]
    linarith
  exact (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp (by exact_mod_cast he)

end Size

end BoxMoments.Projection
