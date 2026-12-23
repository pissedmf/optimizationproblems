module

public import BoxMoments.Analysis.Mixed

/-!
# Collision sets, reduction and the sumset inequality

The comparison works between unrelated finite target spaces. This makes
it possible to keep the old supports when reducing a modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β γ ι : Type*} [DecidableEq β] [DecidableEq γ]

/-- The absolute value weight, still regarded as a complex weight. -/
def absolute (w : α → ℂ) (x : α) : ℂ := ‖w x‖

theorem mass_absolute (s : Finset α) (w : α → ℂ) :
    mass s (absolute w) = mass s w := by simp [mass, absolute]

theorem norm_profile_absolute (s : Finset α) (z : α → β) (w : α → ℂ) (t : β) :
    ‖profile s z (absolute w) t‖ = ∑ x ∈ fibre s z t, ‖w x‖ := by
  simp only [profile, absolute, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)

theorem profile_le_absolute (s : Finset α) (z : α → β) (w : α → ℂ) (t : β) :
    ‖profile s z w t‖ ≤ ‖profile s z (absolute w) t‖ := by
  rw [norm_profile_absolute]
  exact norm_sum_le _ _

/-- Sum over ordered pairs, including diagonal pairs. -/
def collisions (s : Finset α) (z : α → β) (w : α → ℂ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ fibre s z (z x), ‖w x‖ * ‖w y‖

theorem absolute_identity [Fintype β] (s : Finset α) (z : α → β) (w : α → ℂ) :
    mass univ (profile s z (absolute w)) = collisions s z w := by
  unfold collisions
  rw [← sum_fiberwise s z]
  refine sum_congr rfl fun t _ => ?_
  rw [norm_profile_absolute, sq, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum, (mem_filter.mp hx).2]

theorem collisions_mono (s : Finset α) (z : α → β) (v : α → γ) (w : α → ℂ)
    (h : ∀ x ∈ s, ∀ y ∈ s, z x = z y → v x = v y) :
    collisions s z w ≤ collisions s v w := by
  refine sum_le_sum fun x hx => sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro y hy
    rcases mem_filter.mp hy with ⟨hy, he⟩
    exact mem_filter.mpr ⟨hy, h y hy x hx he⟩
  · exact fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem profile_reduction [Fintype β] [Fintype γ] (s : Finset α)
    (z : α → β) (v : α → γ) (w : α → ℂ)
    (h : ∀ x ∈ s, ∀ y ∈ s, z x = z y → v x = v y) :
    mass univ (profile s z w) ≤ mass univ (profile s v (absolute w)) := by
  refine le_trans ?_ (le_of_eq (absolute_identity s v w).symm)
  refine le_trans ?_ (collisions_mono s z v w h)
  rw [← absolute_identity]
  exact sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (profile_le_absolute _ _ _ t) _

theorem indicator_energy [Fintype β] (s : Finset α) (z : α → β) :
    mass univ (profile s z (fun _ => 1)) = ∑ x ∈ s, ((fibre s z (z x)).card : ℝ) := by
  have h : absolute (fun _ : α => 1) = fun _ => 1 := by funext x; simp [absolute]
  simpa [h, collisions] using absolute_identity s z (fun _ => 1)

/-- Cauchy on the actual image. The ambient frequency space may be much larger. -/
theorem card_sq_le_image [Fintype β] (s : Finset α) (z : α → β) :
    (s.card : ℝ) ^ 2 ≤ ((s.image z).card : ℝ) * mass univ (profile s z (fun _ => 1)) := by
  have ht : ∑ t ∈ s.image z, profile s z (fun _ => 1) t = (s.card : ℂ) := by
    rw [show (∑ t ∈ s.image z, profile s z (fun _ => 1) t) = ∑ _x ∈ s, (1 : ℂ) from
      sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem z hx) _]
    simp
  have h := sum_norm_sq_le (s.image z) (profile s z (fun _ => 1))
  rw [ht, Complex.norm_natCast] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

omit [DecidableEq γ] in
theorem card_image_le_labels (s : Finset α) (z : α → β)
    (t : Finset γ) (v : α → γ) (hv : ∀ x ∈ s, v x ∈ t)
    (h : ∀ x ∈ s, ∀ y ∈ s, v x = v y → z x = z y) :
    (s.image z).card ≤ t.card := by
  have hh : ∀ u : s.image z, ∃ x ∈ s, z x = u.val := fun u => mem_image.mp u.property
  choose x hx hz using hh
  refine card_le_card_of_injective (f := fun u => ⟨v (x u), hv _ (hx u)⟩) ?_
  intro u w he
  apply Subtype.ext
  exact (hz u).symm.trans ((h _ (hx u) _ (hx w) (congrArg Subtype.val he)).trans (hz w))

omit [DecidableEq γ] in
/-- A finer label that determines the target can also be used in Cauchy. -/
theorem card_sq_le_labels [Fintype β] (s : Finset α) (z : α → β)
    (t : Finset γ) (v : α → γ) (hv : ∀ x ∈ s, v x ∈ t)
    (h : ∀ x ∈ s, ∀ y ∈ s, v x = v y → z x = z y) :
    (s.card : ℝ) ^ 2 ≤ (t.card : ℝ) * mass univ (profile s z (fun _ => 1)) := by
  have hc := card_image_le_labels s z t v hv h
  exact (card_sq_le_image s z).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mass_nonneg _ _))

section Mixed

variable [Fintype ι] [DecidableEq ι] {q r : ℕ} [NeZero q] [NeZero r]

omit [DecidableEq ι] in
theorem tensor_absolute (w : ι → α → ℂ) :
    tensor (fun i => absolute (w i)) = absolute (tensor w) := by
  funext x
  simp [tensor, absolute, norm_prod]

theorem mixed_reduction (s : ι → Finset α) (z : ι → α → ZMod q)
    (v : ι → α → ZMod r) (w : ι → α → ℂ)
    (h : ∀ x ∈ box s, ∀ y ∈ box s, total z x = total z y → total v x = total v y) :
    mixed s z w ≤ mixed s v (fun i => absolute (w i)) := by
  rw [mixed_profile, mixed_profile, tensor_absolute]
  exact profile_reduction _ _ _ _ h

theorem mixed_ones (s : ι → Finset α) (z : ι → α → ZMod q) :
    mixed s z (fun _ _ => 1) = mass univ (profile (box s) (total z) (fun _ => 1)) := by
  rw [mixed_profile, show tensor (fun (_ : ι) (_ : α) => (1 : ℂ)) = (fun _ => 1) by
    funext x; simp [tensor]]

/-- All the sumset consequences in section 7 use this exact inequality. -/
theorem mixed_sumset (s : ι → Finset α) (z : ι → α → ZMod q) {B : ℝ}
    (h : mixed s z (fun _ _ => 1) ≤ B * weightMass s (fun _ _ => 1))
    (hn : ∀ i, (s i).Nonempty) :
    (∏ i, ((s i).card : ℝ)) ≤ (((box s).image (total z)).card : ℝ) * B := by
  have hp : (0 : ℝ) < ∏ i, ((s i).card : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast (hn i).card_pos
  have ht := card_sq_le_image (box s) (total z)
  rw [← mixed_ones, card_box, Nat.cast_prod, sq] at ht
  simp only [weightMass, mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left h (by positivity))

end Mixed

end BoxMoments
