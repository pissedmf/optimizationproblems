module

public import BoxMoments.Obstruction.Depth

/-!
# The two length exponents in the obstruction

Write P as the twelfth power of a positive real. All comparisons
after this substitution use only natural exponents.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Filter

def root (P : ℕ) : ℝ := (P:ℝ)^((1:ℝ)/12)
def width (P : ℕ) := ⌊(P:ℝ)^((5:ℝ)-1/12)⌋₊
def span (P : ℕ) := ⌈root P ^ 3⌉₊

theorem root_pow (P : ℕ) : root P ^ 12 = P := by
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem width_eq (P : ℕ) : width P = ⌊root P ^ 59⌋₊ := by
  rw [width,root,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem large : ∀ᶠ P : ℕ in atTop, 10 ≤ root P := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1:ℝ)/12 by norm_num)).comp tendsto_natCast_atTop_atTop
  exact ht.eventually (eventually_ge_atTop _)

variable {P : ℕ}

theorem width_pos (h : 10 ≤ root P) : 0 < width P := by
  rw [width_eq]
  exact Nat.floor_pos.mpr (one_le_pow₀ (by linarith))

theorem width_lower (h : 10 ≤ root P) : root P ^ 59 ≤ 2*(width P:ℝ) := by
  have ht : (1:ℝ) ≤ width P := Nat.one_le_cast.mpr (width_pos h)
  rw [width_eq] at ht ⊢
  linarith [Nat.lt_floor_add_one (root P^59)]

theorem room (h : 10 ≤ root P) : 3*(2*span P+1)^3 < P-1 := by
  have hx : 1 ≤ root P := by linarith
  have ht : 1 ≤ root P ^ 3 := one_le_pow₀ hx
  have hu : 2 * (span P:ℝ)+1 ≤ 5 * root P^3 := by
    unfold span
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht)]
  have hv : 1000 ≤ root P ^ 3 := by
    exact (show (1000:ℝ) = 10^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) h 3)
  have he : (3:ℝ)*(2*(span P:ℝ)+1)^3 + 1 < (P:ℝ) := by
    calc
      _ ≤ 3*(5*root P^3)^3 + 1 := by gcongr
      _ = 375*root P^9 + 1 := by ring
      _ < 1000 * root P^9 := by linarith [show 1 ≤ root P^9 from one_le_pow₀ hx]
      _ ≤ root P^3 * root P^9 := mul_le_mul_of_nonneg_right hv (pow_nonneg (zero_le_one.trans hx) _)
      _ = _ := by rw [← pow_add]; exact root_pow P
  have hh : 3*(2*span P+1)^3 + 1 < P := by exact_mod_cast he
  omega

theorem span_lt (h : 10 ≤ root P) : span P < P := by
  have hv := room h
  have ht := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (2*span P+1)
  omega

end BoxMoments.Obstruction
