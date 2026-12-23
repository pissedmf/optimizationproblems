module

public import BoxMoments.Pairing.FromProfiles
public import BoxMoments.Analysis.Cover

/-!
# Bounds on a fixed pair of depths

The reading can depend on the two depths. This version uses the full
residue classes even if the smaller depth is on the other side.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q a b : ℕ} [NeZero q] {c d : ZMod q} {s t S T : Finset ℤ} {K B : ℝ}

theorem InClass.restrict (h : InClass s b) (ha : a ∣ b) : InClass s a :=
  fun _ hx _ hy => (Int.natCast_dvd_natCast.mpr ha).trans (h _ hx _ hy)

theorem pair_count {E : Finset (ℤ × ℤ)} (h : E ⊆ s ×ˢ t) (hB : 0 ≤ B)
    (hc : ∀ u, ((fibre E (phase c d) u).card : ℝ) ≤ B) (w v : ℤ → ℂ) :
    profNorm E (phase c d) (pairWeight w v) ≤ √B * (twoNorm s w * twoNorm t v) := by
  refine (profile_norm_bound _ _ _ hB hc).trans ?_
  rw [← pair_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold twoNorm
  rw [mass_absolute]
  exact Real.sqrt_le_sqrt (mass_mono h _)

theorem EstimateAt.cell_le (h : EstimateAt S T c d a b K) (hf : Full c d)
    (hs : s ⊆ S) (ht : t ⊆ T) (hu : ∀ x ∈ s, IsUnit (x : ZMod q))
    (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (he : (cell (reciprocal c) (reciprocal d) s t a b).Nonempty) (w v : ℤ → ℂ) :
    cross (cell (reciprocal c) (reciprocal d) s t a b) (pairWeight w v) (pairWeight w v) ≤
      K^2 * (mass s w * mass t v) :=
  matched_bound cell_subset cell_matched
    (h.restricted (classData_of_cell hf hu hv he) hs ht hu hv w v)

omit [NeZero q] in
theorem flip_cell (c d : ZMod q) (s t : Finset ℤ) (a b : ℕ) :
    (cell (reciprocal c) (reciprocal d) s t a b).image dual ⊆
      cell (reciprocal c) (reciprocal (-d)) s t b a := by
  rw [neg_reciprocal]
  intro e he
  obtain ⟨e',he',rfl⟩ := mem_image.mp he
  exact cell_swap he'

theorem EstimateAt.flip_le (h : EstimateAt S T c (-d) b a K) (hf : Full c d)
    (hs : s ⊆ S) (ht : t ⊆ T) (hu : ∀ x ∈ s, IsUnit (x : ZMod q))
    (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (he : (cell (reciprocal c) (reciprocal d) s t a b).Nonempty) (w v : ℤ → ℂ) :
    cross (cell (reciprocal c) (reciprocal d) s t a b) (pairWeight w v) (pairWeight w v) ≤
      K^2 * (mass s w * mass t v) := by
  have hh := flip_cell c d s t a b
  rw [← dual_cross]
  exact (cross_mono hh _ _).trans (h.cell_le hf.neg hs ht hu hv ((he.image dual).mono hh) w v)

end BoxMoments.Pairing
