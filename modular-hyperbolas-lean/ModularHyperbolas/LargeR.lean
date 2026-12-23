module

public import ModularHyperbolas.Anchors

/-!
# The large fibre power in Section 10

The cost of fixing partners is sublinear. Thus one may fix the number of
sites before the constants implicit in the height comparisons are chosen.
-/

@[expose] public section

namespace ModularHyperbolas.Anchors

open Filter Topology Finset

/-- The allowance `L_A(r)` of Lemma 8.2, including the paper's two extra blocks. -/
noncomputable def budget (A r : ℕ) : ℕ :=
  (A - 1) * (⌈(A : ℝ) * Real.log r⌉₊ + 2)

/-- The original allowance suffices even when any one of several marks may be used. -/
theorem fixed_sites_within_budget {α : Type*} [DecidableEq α]
    (S : Finset α) (A : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    (good : Finset α → α → Prop)
    (hgood : ∀ T ∈ S.powersetCard A, ∃ i ∈ T, good T i) :
    ∃ J ⊆ S, #J ≤ budget A #S ∧
      ∀ i ∈ S, i ∉ J → ∃ P ⊆ J, #P = A - 1 ∧ good (insert i P) i := by
  obtain ⟨J, hJ, hs, hd⟩ := choosing_fixed_sites_of_exists S A hA hr good hgood
  exact ⟨J, hJ, hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by decide) _)), hd⟩

/-- The proportion of sites reserved as fixed partners tends to zero. -/
theorem budget_div_tendsto_zero (A : ℕ) :
    Tendsto (fun r : ℕ => (budget A r : ℝ) / r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun r : ℕ => (3 : ℝ) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ((hlog.const_mul (A : ℝ)).add hc).const_mul ((A - 1 : ℕ) : ℝ)
  simp only [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α := ℝ) A) hlogr)
  unfold budget
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For all sufficiently large `r`, the positive linear gap beats the loss
from fixed sites and the two constant terms in the height comparison. -/
theorem eventually_gap (A : ℕ) (ρ t γ C₁ : ℝ) (hgap : t * (1 - γ) < ρ) :
    ∀ᶠ r : ℕ in atTop, ρ * (budget A r : ℝ) + C₁ + 2 < (r : ℝ) * (ρ - t * (1 - γ)) := by
  have hc : Tendsto (fun r : ℕ => (C₁ + 2) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((budget_div_tendsto_zero A).const_mul ρ).add hc
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const (sub_pos.mpr hgap), eventually_gt_atTop 0] with r hlt hr
  rw [← mul_div_assoc, ← add_div, ← add_assoc, div_lt_iff₀ (by positivity)] at hlt
  rwa [mul_comm (r : ℝ)]

end ModularHyperbolas.Anchors
