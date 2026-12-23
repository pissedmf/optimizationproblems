module

public import BoxMoments.Polynomial.Paths

/-!
# The path estimate at the endpoint

Both the strict to short step and the arbitrary real-length tiling
are proved at the same degree cutoff. Translation of the box does
not change the polynomial system in this formulation.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monomial budget of a sparse window. -/
def Fits (Λ : Finset (ι → ℕ)) (L : ι → ℝ) (Q : ℝ) : Prop :=
  ∀ e ∈ Λ, budget e L univ ≤ Q

structure Strict (Λ : Finset (ι → ℕ)) (K : ℕ) (α γ A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ (q : ℕ), 1 < q → ∀ (F : Systems ι q) (a : ι → ℤ) (H : ι → ℕ),
    (∀ i, 0 < H i) → Fits Λ (sides H) ((q : ℝ) ^ (1 - γ)) →
    ∀ E ⊆ sites a H, (∀ x ∈ E, Good Λ F K x) → (E.card : ℝ) ≤ A * volume H ^ α

structure Short (Λ : Finset (ι → ℕ)) (K : ℕ) (ε A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ (q : ℕ), 1 < q → ∀ (F : Systems ι q) (a : ι → ℤ) (H : ι → ℕ),
    (∀ i, 0 < H i) → Fits Λ (sides H) q →
    ∀ E ⊆ sites a H, (∀ x ∈ E, Good Λ F K x) → (E.card : ℝ) ≤ A * volume H ^ ε

structure Tiled (Λ : Finset (ι → ℕ)) (K : ℕ) (ε A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ (q : ℕ), 1 < q → ∀ (F : Systems ι q) (a : ι → ℤ) (H : ι → ℕ) (L : ι → ℝ),
    (∀ i, 1 ≤ L i) → (∀ i, L i ≤ sides H i) → Fits Λ L q →
    ∀ E ⊆ sites a H, (∀ x ∈ E, Good Λ F K x) →
    (E.card : ℝ) ≤ A * volume H ^ ε * ∏ i, sides H i / L i

variable {Λ : Finset (ι → ℕ)} {K : ℕ} {α γ ε A Q : ℝ} {H : ι → ℕ} {L : ι → ℝ}

omit [DecidableEq ι] in
theorem Fits.smaller (h : Fits Λ L Q) {U : ι → ℝ} (hu : ∀ i, 0 ≤ U i)
    (hh : ∀ i, U i ≤ L i) : Fits Λ U Q :=
  fun e he => (budget_le hu hh _ _).trans (h e he)

theorem Fits.power (h : Fits Λ L Q) (hl : ∀ i, 1 ≤ L i) {t : ℝ} (ht : 0 ≤ t) :
    Fits Λ (fun i => L i ^ t) (Q^t) := by
  intro e he
  rw [budget_power (fun i => zero_le_one.trans (hl i))]
  exact Real.rpow_le_rpow (zero_le_one.trans (budget_ge_one hl _ _)) (h e he) ht

theorem shrink_cost (hH : ∀ i, 0 < H i) (γ : ℝ) :
    (∏ i, sides H i / sides H i ^ (1 - γ)) = volume H ^ γ := by
  have hp (i : ι) : 0 < sides H i := zero_lt_one.trans_le (sides_ge_one hH i)
  rw [volume, vol, ← prod_rpow _ _ (fun i => (hp i).le)]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_sub (hp i), Real.rpow_one, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hp i).ne']

theorem Strict.short (h : Strict Λ K α γ A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : α + γ ≤ ε) : Short Λ K ε (3 ^ Fintype.card ι * A) := by
  have hA := h.nonneg
  refine ⟨by positivity, ?_⟩
  intro q hq F a H hH hfit E hs hgood
  let L (i : ι) := sides H i ^ (1 - γ)
  have hM := volume_ge_one hH
  have hp := zero_lt_one.trans_le hM
  have hl (i : ι) : 1 ≤ L i := Real.one_le_rpow (sides_ge_one hH i) (sub_nonneg.mpr hg')
  have hh (i : ι) : L i ≤ sides H i := by
    simpa [L] using Real.rpow_le_rpow_of_exponent_le (sides_ge_one hH i) (show 1 - γ ≤ 1 by linarith)
  have ht : Fits Λ (sides (Tiles.width L)) ((q : ℝ) ^ (1 - γ)) :=
    (hfit.power (sides_ge_one hH) (sub_nonneg.mpr hg')).smaller
      (fun _ => Nat.cast_nonneg _) (Tiles.width_le hl)
  have hu := Tiles.width_pos hl
  calc
    _ ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / L i) * (A * volume H ^ α) := by
      refine Tiles.transfer hs hl hh (by positivity) ?_
      intro b S hse hS
      exact (h.bound q hq F b _ hu ht S hS (fun x hx => hgood x (hse hx))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (volume_nonneg _)
          (volume_mono (Tiles.width_le_nat hl hh)) ha) hA)
    _ = 3 ^ Fintype.card ι * A * volume H ^ (α + γ) := by
      unfold L
      rw [shrink_cost hH, Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM he) (by positivity)

theorem Short.tiled (h : Short Λ K ε A) (he : 0 ≤ ε) :
    Tiled Λ K ε (3 ^ Fintype.card ι * A) := by
  have hA := h.nonneg
  refine ⟨by positivity, ?_⟩
  intro q hq F a H L hl hh hfit E hs hgood
  have hm := volume_nonneg H
  have ht := hfit.smaller (fun _ => Nat.cast_nonneg _) (Tiles.width_le hl)
  have hu := Tiles.width_pos hl
  calc
    _ ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / L i) * (A * volume H ^ ε) := by
      refine Tiles.transfer hs hl hh (by positivity) ?_
      intro b S hse hS
      exact (h.bound q hq F b _ hu ht S hS (fun x hx => hgood x (hse hx))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (volume_nonneg _)
          (volume_mono (Tiles.width_le_nat hl hh)) he) hA)
    _ = _ := by ring

/-- Both estimates of Theorem 1.1 from its strict range. -/
theorem endpoint (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : Strict Λ (cutoff Λ ε) (ε / 2) (ε / 4) A) :
    Short Λ (cutoff Λ ε) ε (3 ^ Fintype.card ι * A) ∧
    Tiled Λ (cutoff Λ ε) ε (3 ^ Fintype.card ι * (3 ^ Fintype.card ι * A)) := by
  have hs := h.short (ε := ε) (by positivity) (by positivity) (by linarith) (by linarith)
  exact ⟨hs, hs.tiled hε.le⟩

end BoxMoments.Path
