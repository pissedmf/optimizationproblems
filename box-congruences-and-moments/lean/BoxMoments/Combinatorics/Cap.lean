module

public import BoxMoments.Combinatorics.Scale

/-!
# An additional cap on the total volume

Truncating a monotone multiplicatively submodular capacity preserves
submodularity. The resulting allocation has just one extra term in its
cost, even though the capacity has been truncated on every subset.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*} [DecidableEq ι] {r : Finset ι → ℝ} {B : ℝ} {m : ι → ℕ}

theorem Capacity.truncate (hr : Capacity r) (hmono : Monotone r) (hb : 1 ≤ B) :
    Capacity (fun J => min (r J) B) := by
  refine ⟨by rw [hr.empty,min_eq_left hb],fun J => le_min (hr.unit J) hb,?_⟩
  intro J K
  have hu := zero_le_one.trans (hr.unit (J ∪ K))
  have hi := zero_le_one.trans (le_min (hr.unit (J ∩ K)) hb)
  have hc := zero_le_one.trans hb
  rcases le_total (r J) B with hj|hj
  · rw [min_eq_left hj]
    rcases le_total (r K) B with hk|hk
    · rw [min_eq_left hk]
      exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hi hu).trans (hr.submodular J K)
    · rw [min_eq_right hk,mul_comm (r J)]
      exact mul_le_mul (min_le_right _ _) ((min_le_left _ _).trans
        (hmono inter_subset_left)) hi hc
  · rw [min_eq_right hj]
    exact mul_le_mul (min_le_right _ _) (min_le_min (hmono inter_subset_right) le_rfl) hi hc

omit [DecidableEq ι] in
theorem joint_monotone (hm : ∀ i, 0 < m i) : Monotone (joint m) := by
  intro J K h
  exact Nat.cast_le.mpr (Nat.le_of_dvd (lcm_pos hm K) (lcm_mono h))

variable [Fintype ι] {H : ι → ℝ}

theorem cap_cost (hr : Capacity r) (hH : ∀ i, 1 ≤ H i) (hb : 1 ≤ B) :
    worst H (fun J => min (r J) B) = max (worst H r) (vol H univ / B) := by
  have hv (J : Finset ι) := zero_le_one.trans (vol_one_le hH J)
  apply le_antisymm
  · refine worst_le.mpr fun J => ?_
    rcases le_total (r J) B with hj|hj
    · rw [min_eq_left hj]
      exact (subset_le_worst H r J).trans (le_max_left _ _)
    · rw [min_eq_right hj]
      exact (div_le_div_of_nonneg_right (vol_mono hH (subset_univ J))
        (zero_le_one.trans hb)).trans (le_max_right _ _)
  · have h (J : Finset ι) := subset_le_worst H (fun K => min (r K) B) J
    have hp (J : Finset ι) := zero_lt_one.trans_le (le_min (hr.unit J) hb)
    exact max_le (worst_le.mpr fun J =>
      (div_le_div_of_nonneg_left (hv J) (hp J) (min_le_left _ _)).trans (h J))
      ((div_le_div_of_nonneg_left (hv univ) (hp univ) (min_le_right _ _)).trans (h univ))

theorem allocate_cap (hm : ∀ i, 0 < m i) (hH : ∀ i, 1 ≤ H i) (hb : 1 ≤ B) :
    ∃ L, Feasible H (joint m) L ∧ vol L univ ≤ B ∧
      (∏ i, H i / L i) = max (scale H m) (vol H univ / B) := by
  have hr := joint_capacity hm
  obtain ⟨L,_,hf,_,he⟩ := allocate (hr.truncate (joint_monotone hm) hb) hH
  rw [cap_cost hr hH hb] at he
  exact ⟨L,⟨hf.lower,hf.upper,fun J => (hf.subset J).trans (min_le_left _ _)⟩,
    (hf.subset univ).trans (min_le_right _ _),he⟩

end BoxMoments
