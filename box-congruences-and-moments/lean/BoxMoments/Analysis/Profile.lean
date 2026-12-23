module

public import BoxMoments.Analysis.Triangular

/-!
# The profile norm and stratification

A bound on fibres after labels are fixed costs no extra factor for
triangular labels. An unrestricted stratification costs its cardinality
in the norm, or the square of its cardinality in the energy.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β γ δ : Type*} {n : ℕ}

/-- Counting-measure 2-norm on a finite set. -/
def twoNorm (s : Finset α) (w : α → ℂ) := √(mass s w)

theorem twoNorm_nonneg (s : Finset α) (w : α → ℂ) : 0 ≤ twoNorm s w := Real.sqrt_nonneg _

@[simp] theorem twoNorm_sq (s : Finset α) (w : α → ℂ) : twoNorm s w ^ 2 = mass s w :=
  Real.sq_sqrt (mass_nonneg _ _)

theorem twoNorm_add (s : Finset α) (f g : α → ℂ) :
    twoNorm s (fun x => f x + g x) ≤ twoNorm s f + twoNorm s g := by
  apply (sq_le_sq₀ (twoNorm_nonneg _ _) (add_nonneg (twoNorm_nonneg _ _)
    (twoNorm_nonneg _ _))).mp
  rw [twoNorm_sq, add_sq, twoNorm_sq, twoNorm_sq]
  have h : ∑ x ∈ s, ‖f x‖ * ‖g x‖ ≤ twoNorm s f * twoNorm s g :=
    Real.sum_mul_le_sqrt_mul_sqrt s _ _
  calc
    _ ≤ ∑ x ∈ s, (‖f x‖ + ‖g x‖)^2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ = mass s f + 2 * (∑ x ∈ s, ‖f x‖ * ‖g x‖) + mass s g := by
      simp only [mass, add_sq, sum_add_distrib, mul_assoc, mul_sum]
    _ ≤ _ := by linarith

theorem twoNorm_sum (s : Finset α) (t : Finset β) (f : β → α → ℂ) :
    twoNorm s (fun x => ∑ b ∈ t, f b x) ≤ ∑ b ∈ t, twoNorm s (f b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [twoNorm, mass]
  | @insert b t hb ih =>
    simp only [sum_insert hb]
    exact (twoNorm_add _ _ _).trans (add_le_add le_rfl ih)

/-- Exact decomposition into labelled profiles. -/
theorem profile_split [DecidableEq β] [DecidableEq γ] (E : Finset α) (z : α → β)
    (l : α → γ) (t : Finset γ) (hl : ∀ x ∈ E, l x ∈ t) (w : α → ℂ) :
    profile E z w = fun u => ∑ b ∈ t, profile (fibre E l b) z w u := by
  funext u
  have h : ∀ x ∈ fibre E z u, l x ∈ t := fun x hx => hl x (mem_filter.mp hx).1
  unfold profile
  rw [← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl fun b _ => by simp only [fibre, filter_filter, and_comm]

theorem twoNorm_split [DecidableEq β] [DecidableEq γ] (s : Finset β) (E : Finset α)
    (z : α → β) (l : α → γ) (t : Finset γ) (hl : ∀ x ∈ E, l x ∈ t) (w : α → ℂ) :
    twoNorm s (profile E z w) ≤ ∑ b ∈ t, twoNorm s (profile (fibre E l b) z w) := by
  rw [profile_split E z l t hl]
  exact twoNorm_sum s t (fun b => profile (fibre E l b) z w)

variable [Fintype β] [DecidableEq β] [DecidableEq γ]

theorem profile_norm_bound (E : Finset α) (z : α → β) (w : α → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t, ((fibre E z t).card : ℝ) ≤ B) :
    twoNorm univ (profile E z w) ≤ √B * twoNorm E w := by
  unfold twoNorm
  rw [← Real.sqrt_mul hB]
  exact Real.sqrt_le_sqrt (profile_bound _ _ _ h)

/-- The weighted conclusion of Lemma 8.2. The fibre hypothesis is imposed
only on labels occurring on the corresponding lists. -/
theorem triangular_profile (s : Fin n → Finset α) (w : Fin n → α → ℂ)
    (E : Finset (Fin n → α)) (z : (Fin n → α) → β) (l : Fin n → α → γ)
    (hs : E ⊆ box s) (hl : Triangular E l) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b ∈ box (labels s l), ∀ t, ((fibre (fibre E (labelVec l) b) z t).card : ℝ) ≤ B) :
    twoNorm univ (profile E z (tensor w)) ≤ √B * √(weightMass s w) := by
  have hmem : ∀ x ∈ E, labelVec l x ∈ box (labels s l) :=
    fun x hx => mem_box.mpr fun i => mem_image_of_mem _ (mem_box.mp (hs hx) i)
  refine (twoNorm_split _ _ _ _ _ hmem _).trans ?_
  refine (sum_le_sum fun b hb => profile_norm_bound _ _ _ hB (h b hb)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (triangular_mass s _ E l w hs hl) (Real.sqrt_nonneg _)

/-- No dependence on the number of possible label vectors. -/
theorem triangular_energy (s : Fin n → Finset α) (w : Fin n → α → ℂ)
    (E : Finset (Fin n → α)) (z : (Fin n → α) → β) (l : Fin n → α → γ)
    (hs : E ⊆ box s) (hl : Triangular E l) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b ∈ box (labels s l), ∀ t, ((fibre (fibre E (labelVec l) b) z t).card : ℝ) ≤ B) :
    mass univ (profile E z (tensor w)) ≤ B * weightMass s w := by
  have hm : 0 ≤ weightMass s w := by rw [← tensor_mass]; exact mass_nonneg _ _
  have ht := pow_le_pow_left₀ (twoNorm_nonneg _ _) (triangular_profile s w E z l hs hl hB h) 2
  rwa [twoNorm_sq, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hm] at ht

/-- Strata can carry distinct triangular labellings. -/
theorem stratified_energy [DecidableEq δ] (s : Fin n → Finset α) (w : Fin n → α → ℂ)
    (z : (Fin n → α) → β) (e : (Fin n → α) → δ) (d : Finset δ)
    (E : Finset (Fin n → α)) (hs : E ⊆ box s)
    (he : ∀ x ∈ E, e x ∈ d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ d, ∃ l : Fin n → α → γ, Triangular (fibre E e a) l ∧
      ∀ b ∈ box (labels s l), ∀ t,
        ((fibre (fibre (fibre E e a) (labelVec l) b) z t).card : ℝ) ≤ B) :
    mass univ (profile E z (tensor w)) ≤ (d.card : ℝ)^2 * B * weightMass s w := by
  have hm : 0 ≤ weightMass s w := by rw [← tensor_mass]; exact mass_nonneg _ _
  have ht : twoNorm univ (profile E z (tensor w)) ≤
      (d.card : ℝ) * (√B * √(weightMass s w)) := by
    refine (twoNorm_split _ _ _ _ _ he _).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a ha => ?_
    obtain ⟨l, hl, hh⟩ := h a ha
    exact triangular_profile s w _ _ l ((filter_subset _ _).trans hs) hl hB hh
  have hh := pow_le_pow_left₀ (twoNorm_nonneg _ _) ht 2
  rwa [twoNorm_sq, mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hm, ← mul_assoc] at hh

end BoxMoments
