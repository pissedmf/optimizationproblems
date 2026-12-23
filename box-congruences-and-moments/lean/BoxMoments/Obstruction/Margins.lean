module

public import BoxMoments.Obstruction.Lengths

/-!
# Explicit constants for comparable primes

A long period has normalized size at least P^(1/12)/(4 C^18).
Every pair area exceeds its edge modulus by a factor of at least
P^(11/6)/(4 C^8). Both estimates are uniform across the orientations.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods

structure Comparable (P p r s : ℕ) (C : ℝ) : Prop where
  one : 1 ≤ C
  hp : (p:ℝ) ≤ C*P
  hr : (r:ℝ) ≤ C*P
  hs : (s:ℝ) ≤ C*P

variable {P p r s : ℕ} {C : ℝ} {w : Triple}

theorem Comparable.turn (h : Comparable P p r s C) : Comparable P r s p C :=
  ⟨h.one,h.hr,h.hs,h.hp⟩

theorem lower_square (hl : 10 ≤ root P) : root P^118 ≤ 4*(width P:ℝ)^2 := by
  have hn : 0 ≤ root P := by linarith
  convert! pow_le_pow_left₀ (pow_nonneg hn 59) (width_lower hl) 2 using 1 <;> ring

theorem pair_margin (h : Primes P p r s) (hc : Comparable P p r s C)
    (hl : 10 ≤ root P) :
    (P:ℝ)^((11:ℝ)/6) / (4*C^8) ≤ areaRatio (width P) p r s := by
  have hn := zero_lt_one.trans_le hc.one
  have hp := h.hp.pos
  have hr := h.hr.pos
  have hs := h.hs.pos
  have ht : (P:ℝ)^((11:ℝ)/6) = root P ^ 22 := by
    rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [ht,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < p^6*(r:ℝ)*s by positivity)
  rw [mul_right_comm (areaRatio _ _ _ _),area_identity h]
  have ha : 0 < root P := by linarith
  calc
    _ ≤ root P^22 * ((C*P)^6*(C*P)*(C*P)) := by
      have := hc.hp; have := hc.hr; have := hc.hs; gcongr
    _ = root P^118 * C^8 := by rw [← root_pow P]; ring
    _ ≤ 4*(width P:ℝ)^2 * C^8 := mul_le_mul_of_nonneg_right (lower_square hl) (by positivity)
    _ = _ := by ring

theorem period_margin (h : Primes P p r s) (hc : Comparable P p r s C)
    (hl : 10 ≤ root P) (hw : P^6*span P < height w) :
    root P / (4*C^18) ≤ ratio (width P) p r s w := by
  have hn := zero_lt_one.trans_le hc.one
  have hp := h.hp.pos
  have hr := h.hr.pos
  have hs := h.hs.pos
  have ha : 0 < root P := by linarith
  have ht : (P:ℝ)^6 * root P^3 ≤ (height w:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans ?_
    change (P:ℝ)^6 * (span P:ℝ) ≤ _
    exact_mod_cast hw.le
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((p:ℝ)*r*s)^6 by positivity)
  rw [mul_right_comm (ratio _ _ _ _ _),ratio_identity h (width_pos hl)]
  calc
    _ ≤ root P * ((C*P)*(C*P)*(C*P))^6 := by
      have := hc.hp; have := hc.hr; have := hc.hs; gcongr
    _ = ((P:ℝ)^6*root P^3 * (P:ℝ)^2) * root P^118 * C^18 := by rw [← root_pow P]; ring
    _ ≤ (norm (width P) p r s w * width P) * (4*(width P:ℝ)^2) * C^18 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul
        ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (max_le_norm h (width_pos hl) w))
        (lower_square hl) (by positivity) ?_) (by positivity)
      exact (show 0 ≤ (height w:ℝ)*P^2 by positivity).trans (max_le_norm h (width_pos hl) w)
    _ = _ := by ring

end BoxMoments.Obstruction
