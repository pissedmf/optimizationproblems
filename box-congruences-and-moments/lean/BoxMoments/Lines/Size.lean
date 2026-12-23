module

public import BoxMoments.Lines.Piece
public import BoxMoments.Pairing.Orient

/-!
# Absorbing the divisor count in the size of the line
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Lines

open Patch

variable {α : ℝ} {k : ℕ}

theorem divisor (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G : ℕ in atTop, ∀ N : ℕ, 0 < N → N ≤ G^k →
      (N.divisors.card:ℝ) ≤ (G:ℝ)^(α/4) := by
  have he : 0 < (α/8)/(k:ℝ) := by positivity
  obtain ⟨C,hC,h⟩ := Pairing.divisor_subpower he
  filter_upwards [((tendsto_rpow_atTop (show 0 < α/8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with G hc hg
  intro N hn hN
  refine (h N hn).trans ?_
  calc
    _ ≤ (G:ℝ)^(α/8)*(G:ℝ)^(α/8) :=
      mul_le_mul hc (upper_power hk hN (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring

theorem retain {G N T W : ℕ} (hg : 0 < G) (hc : (N.divisors.card:ℝ) ≤ (G:ℝ)^(α/4))
    (ht : (G:ℝ)^(α/2) ≤ T) (hw : T ≤ N.divisors.card * W) :
    (G:ℝ)^(α/4) ≤ W := by
  apply le_of_mul_le_mul_left _ (show 0 < (G:ℝ)^(α/4) by positivity)
  rw [← Real.rpow_add (by positivity),show α/4+α/4 = α/2 by ring]
  apply ht.trans
  exact (show (T:ℝ) ≤ N.divisors.card * (W:ℝ) by exact_mod_cast hw).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

end BoxMoments.Lines
