module

public import BoxMoments.Positivity.Products
public import Mathlib.Tactic.Positivity

/-!
# Choosing the step before the birational model

Here `v` is the maximal volume, `m` is the mass on the modification,
and `B` bounds the mixed intersections uniformly for the whole list.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity

theorem small_step (p : ℕ) {v B : ℝ} (hv : 0 < v) (hb : 0 ≤ B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ((p:ℝ)+1) * s ≤ 1/4 ∧ p * s * B ≤ v/8 := by
  let n := (p:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  let s := min ((1/4)/n) ((v/8)/(n*(B+1)))
  have hs : 0 < s := by unfold s; positivity
  have h₁ : n * s ≤ 1/4 := by rw [mul_comm]; exact (le_div_iff₀ hn).mp (min_le_left _ _)
  have h₂ : s * (n*(B+1)) ≤ v/8 :=
    (le_div_iff₀ (by positivity : 0 < n * (B+1))).mp (min_le_right _ _)
  have h₃ : (p:ℝ) ≤ n := by unfold n; linarith
  refine ⟨s,hs,?_,h₁,?_⟩
  · have : 1 ≤ n := by unfold n; simp
    linarith [mul_le_mul_of_nonneg_right this hs.le]
  · calc
      _ ≤ n * s * (B+1) := mul_le_mul (mul_le_mul_of_nonneg_right h₃ hs.le)
        (by linarith) hb (by positivity)
      _ = s * (n*(B+1)) := by ring
      _ ≤ _ := h₂

theorem gain (p : ℕ) {v m z b s : ℝ} (hv : 0 < v) (hm : v/2 < m)
    (hgap : v-m < ((p:ℝ)+1) * s * v/8) (hz : 2*m ≤ z)
    (hs : 0 < s) (ht : s ≤ 1) (h₁ : ((p:ℝ)+1) * s ≤ 1/4) (h₂ : p * s * b ≤ v/8) :
    v < (1-s)^(p+1) * m + ((p:ℝ)+1) * s * ((1-s)^p * z - p * s * b) := by
  have mp : 0 < m := by linarith
  have zp : 0 < z := by linarith
  have hp : -2 ≤ -s := by linarith
  have a : 1-((p:ℝ)+1)*s ≤ (1-s)^(p+1) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow hp (p+1)
  have a' := mul_le_mul_of_nonneg_right a mp.le
  have c : 3/4 ≤ (1-s)^p := by
    have h : 1-(p:ℝ)*s ≤ (1-s)^p := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hp p
    linarith
  have c' := mul_le_mul_of_nonneg_right c zp.le
  have d : m+v/8 ≤ (1-s)^p * z - p*s*b := by linarith
  have d' := mul_le_mul_of_nonneg_left d (show 0 ≤ ((p:ℝ)+1) * s by positivity)
  linarith

end BoxMoments.Positivity
