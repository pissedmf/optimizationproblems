module

public import BoxMoments.LocalHeights.Paths

/-!
# Exact equations and the sum of the pole heights

The coefficient space is empty. The correction uses all the coordinate
poles with the same multiplicity, and there is no evaluation divisor.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections PathGeometry

variable {ι : Type*} [Fintype ι] {r K : ℕ} {S : Scale}
    {V : Fibre S ι} {P : Parameters S} {pairs : Datum → Prop}

def allPoles {Q : Chart V r (empty ι)} (z : Site Q) :=
  ∑ j, poles (z.x j)

theorem all_total {Q : Chart V r (empty ι)} (z : Site Q) :
    Sections.total (allPoles z) = ∑ j, ∑ k, hInt (z.x j k) := by
  simp only [allPoles,map_sum,total_poles,Metrics.total]

structure Identities (V : Fibre S ι) (K : ℕ) (R : Inverse P r ι Empty)
    (H : Sections.Model pairs (Option Empty)) (O : H.Y.Point → Prop) where
  lift : Lift V (empty ι) R H O
  main : Equivalent (fun z => H.metric (lift.point z) none)
    (fun z => lift.before z + (2:ℝ) • lift.base z + ((Fintype.card ι:ℝ)/K) • allPoles z)

namespace Identities

variable {R : Inverse P r ι Empty} {H : Sections.Model pairs (Option Empty)}
    {O : H.Y.Point → Prop} (D : Identities V K R H O)

include D in
theorem bounds (hr : 3 ≤ r) :
    ∃ (W : Opens V (Fin r) Empty) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (empty ι) i p x c → HasSize (S.N i) 1 x c →
        ∃ y, O y ∧ Nonempty
          (Equality K H.heights y (S.N i) p x P.slope (R.slope 1) B) := by
  obtain ⟨A,hA,ha⟩ := D.lift.diagonal hr 1
  obtain ⟨B,hB,hb⟩ := combination D.main
  refine ⟨D.lift.chart.W,A+B,add_nonneg hA hB,?_⟩
  filter_upwards [D.lift.chart.large,ha _ (le_add_of_nonneg_right hB)] with i hi hd p x c hw hx
  let z : Site D.lift.chart := ⟨i,p,x,c,hi,hw⟩
  have hm := hd z rfl hx
  have ht : (∑ j, hInt (z.c j)) = ∑ _ : Empty, hInt 0 := by simp
  rw [Lift.Matches,ht] at hm
  obtain ⟨diag,h₁,h₂⟩ := hm
  refine ⟨D.lift.point z,D.lift.inside z,⟨⟨diag,?_⟩⟩⟩
  have hv := hb z
  simp only [all_total] at hv
  rw [h₁,h₂]
  exact (hv.trans (add_le_add le_rfl (le_add_of_nonneg_left hA)))

end Identities

end BoxMoments.LocalHeights
