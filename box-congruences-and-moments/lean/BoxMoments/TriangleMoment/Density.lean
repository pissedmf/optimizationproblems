module

public import BoxMoments.TriangleMoment.Joint

/-!
# The five terms in the triangle density
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Triples Adelic Cycles Conflicts

def density (N : Powers) (D : Layout) (H : Index → ℕ) : ℝ :=
  max 1 (max ((H D.i:ℝ)/(N.M*N.L:ℕ)) (max ((H D.j:ℝ)/(N.M*N.R:ℕ))
    (max ((H D.k:ℝ)/(N.L*N.R:ℕ)) (volume H / N.Q))))

variable {N : Powers} {D : Layout} {m H : Index → ℕ}

theorem singleton (H m : Index → ℕ) (i : Index) :
    vol (sides H) {i} / joint m {i} = (H i:ℝ) / m i := by
  simp [vol,sides,joint]

theorem density_eq (hm : N.Orders D m) (hh : ∀ i, 0 < H i) :
    scale (sides H) m = density N D H := by
  have h₀ : vol (sides H) univ / joint m univ = volume H / N.Q := by
    rw [joint,hm.full,volume]
  have h₁ := singleton H m D.i
  have h₂ := singleton H m D.j
  have h₃ := singleton H m D.k
  rw [hm.i] at h₁
  rw [hm.j] at h₂
  rw [hm.k] at h₃
  unfold density
  rw [← h₀,← h₁,← h₂,← h₃]
  apply le_antisymm
  · apply scale_le.mpr
    intro J
    rcases subset_cases J with rfl|⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · simpa only [vol,joint,prod_empty,lcm_empty,Nat.cast_one,div_one] using
        le_max_left (1:ℝ) _
    · apply le_max_of_le_right
      rcases exhausted _ _ _ D.ij D.ik D.jk i with rfl|rfl|rfl
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_left _ _)
      exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right ?_)))
      rw [joint,joint,hm.all_pairs,hm.full]
      exact div_le_div_of_nonneg_right (vol_mono (sides_ge_one hh) (subset_univ _)) (by positivity)
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  exact max_le (scale_ge_one _ _) (max_le (le_scale _ _ _)
    (max_le (le_scale _ _ _) (max_le (le_scale _ _ _) (le_scale _ _ _))))

end BoxMoments.TriangleMoment
