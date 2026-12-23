module

public import BoxMoments.Analysis.Mixed

/-!
# Partitions chosen before orientation

Only occupied labels are counted. The estimates below allow the orientation
to depend on the chosen tuple of labels.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  {q : ℕ} [NeZero q]

/-- Labels occurring on the list. -/
def labels (s : ι → Finset α) (l : ι → α → β) (i : ι) := (s i).image (l i)

/-- Restriction of each list to its chosen label. -/
def piece (s : ι → Finset α) (l : ι → α → β) (b : ι → β) (i : ι) :=
  fibre (s i) (l i) (b i)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_piece {s : ι → Finset α} {l : ι → α → β} {b : ι → β} {i : ι} {x : α} :
    x ∈ piece s l b i ↔ x ∈ s i ∧ l i x = b i := mem_filter

theorem piece_nonempty {s : ι → Finset α} {l : ι → α → β}
    {b : ι → β} (hb : b ∈ box (labels s l)) (i : ι) : (piece s l b i).Nonempty := by
  rcases mem_image.mp (mem_box.mp hb i) with ⟨x, hx, h⟩
  exact ⟨x, mem_piece.mpr ⟨hx, h⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem piece_subset (s : ι → Finset α) (l : ι → α → β) (b : ι → β) (i : ι) :
    piece s l b i ⊆ s i := filter_subset _ _

theorem wave_split (s : Finset α) (l : α → β) (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) :
    wave s z w u = ∑ b ∈ s.image l, wave (fibre s l b) z w u :=
  (sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem l h) _).symm

theorem mass_split (s : Finset α) (l : α → β) (w : α → ℂ) :
    mass s w = ∑ b ∈ s.image l, mass (fibre s l b) w :=
  (sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem l h) _).symm

theorem product_split (s : ι → Finset α) (z : ι → α → ZMod q) (w : ι → α → ℂ)
    (l : ι → α → β) (u : ZMod q) :
    (∏ i, wave (s i) (z i) (w i) u) =
      ∑ b ∈ box (labels s l), ∏ i, wave (piece s l b i) (z i) (w i) u := by
  have e (i : ι) := wave_split (s i) (l i) (z i) (w i) u
  rw [prod_congr (s₁ := univ) rfl (fun i _ => e i), prod_univ_sum]
  rfl

theorem weightMass_split (s : ι → Finset α) (w : ι → α → ℂ) (l : ι → α → β) :
    weightMass s w = ∑ b ∈ box (labels s l), weightMass (piece s l b) w := by
  unfold weightMass
  rw [prod_congr (s₁ := univ) rfl (fun i _ => mass_split (s i) (l i) (w i)), prod_univ_sum]
  rfl

/-- Cauchy on a general finite collection of frequency functions. -/
theorem meanSq_split (s : Finset α) (f : α → ZMod q → ℂ) :
    meanSq (fun u => ∑ a ∈ s, f a u) ≤ (s.card : ℝ) * ∑ a ∈ s, meanSq (f a) := by
  unfold meanSq
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := s), mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
  exact sum_norm_sq_le s (fun a => f a u)

theorem mixed_split (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (l : ι → α → β) :
    mixed s z w ≤ ((box (labels s l)).card : ℝ) *
      ∑ b ∈ box (labels s l), mixed (piece s l b) z w := by
  unfold mixed
  simp_rw [product_split s z w l]
  exact meanSq_split _ (fun b u => ∏ i, wave (piece s l b i) (z i) (w i) u)

theorem mixed_combine (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (l : ι → α → β) {B : ℝ}
    (h : ∀ b ∈ box (labels s l), mixed (piece s l b) z w ≤ B * weightMass (piece s l b) w) :
    mixed s z w ≤ ((box (labels s l)).card : ℝ) * B * weightMass s w := by
  refine (mixed_split s z w l).trans ?_
  rw [mul_assoc, weightMass_split s w l]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  exact sum_le_sum h

/-- Choose one orientation on each occupied product piece, uniformly in t. -/
theorem mixed_signed_pieces (s : ι → Finset α) (z : ι → α → ZMod q)
    (w : ι → α → ℂ) (l : ι → α → β) {B : ℝ}
    (h : ∀ b ∈ box (labels s l), ∃ σ : ι → Bool, ∀ t,
      ((fibre (box (piece s l b)) (total (orient σ z)) t).card : ℝ) ≤ B) :
    mixed s z w ≤ ((box (labels s l)).card : ℝ) * B * weightMass s w := by
  refine mixed_combine _ _ _ _ fun b hb => ?_
  obtain ⟨σ, hσ⟩ := h b hb
  exact mixed_of_signed_fibres _ _ _ σ hσ

end BoxMoments
