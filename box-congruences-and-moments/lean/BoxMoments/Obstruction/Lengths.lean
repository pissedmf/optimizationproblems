module

public import BoxMoments.Obstruction.Exponents

/-!
# Exact length, volume, pair area and weighted period norm
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods

def length (H p s : ℕ) := (H:ℝ) / ((p:ℝ)*s)

def volume (H p r s : ℕ) := length H p s * length H p r * length H r s

def areaRatio (H p r s : ℕ) := length H p s * length H p r / (p:ℝ)^4

def norm (H p r s : ℕ) (w : Triple) :=
  max ((one w).natAbs / length H p s)
    (max ((two w).natAbs / length H p r) ((three w).natAbs / length H r s))

def ratio (H p r s : ℕ) (w : Triple) :=
  norm H p r s w / (((p:ℝ)*r*s)^4 / volume H p r s)

variable {P p r s H : ℕ} {w : Triple}

theorem length_pos (hh : 0 < H) (hp : 0 < p) (hs : 0 < s) : 0 < length H p s := by
  unfold length; positivity

theorem area_identity (h : Primes P p r s) (H : ℕ) :
    areaRatio H p r s * ((p:ℝ)^6*r*s) = (H:ℝ)^2 := by
  have hp := h.hp.pos
  have hr := h.hr.pos
  have hs := h.hs.pos
  unfold areaRatio length
  field_simp

theorem ratio_identity (h : Primes P p r s) (hh : 0 < H) (w : Triple) :
    ratio H p r s w * ((p:ℝ)*r*s)^6 = norm H p r s w * (H:ℝ)^3 := by
  have hp := h.hp.pos
  have hr := h.hr.pos
  have hs := h.hs.pos
  unfold ratio volume length
  field_simp

theorem entry_le {v : ℕ} {L : ℝ} (hh : 0 < H) (hp : 0 < p) (hs : 0 < s)
    (h₁ : P ≤ p) (h₂ : P ≤ s) (h : (v:ℝ) / length H p s ≤ L) :
    (v:ℝ) * (P:ℝ)^2 ≤ L * H := by
  calc
    _ ≤ (v:ℝ)*((p:ℝ)*s) := by rw [sq]; gcongr
    _ = ((v:ℝ) / length H p s) * H := by unfold length; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem max_le_norm (h : Primes P p r s) (hh : 0 < H) (w : Triple) :
    (height w:ℝ) * (P:ℝ)^2 ≤ norm H p r s w * H := by
  rw [height,Nat.cast_max,Nat.cast_max,max_mul_of_nonneg _ _ (sq_nonneg _),
    max_mul_of_nonneg _ _ (sq_nonneg _),max_le_iff,max_le_iff]
  exact ⟨entry_le hh h.hp.pos h.hs.pos h.lowP h.lowS (le_max_left _ _),
    entry_le hh h.hp.pos h.hr.pos h.lowP h.lowR (le_max_of_le_right (le_max_left _ _)),
    entry_le hh h.hr.pos h.hs.pos h.lowR h.lowS (le_max_of_le_right (le_max_right _ _))⟩

end BoxMoments.Obstruction
