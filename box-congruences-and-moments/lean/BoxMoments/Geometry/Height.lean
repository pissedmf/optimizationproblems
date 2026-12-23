module

public import BoxMoments.Geometry.Cone

/-!
# A common open set for the height estimates

The fixed-pair inequality is isolated from the geometric construction.
Both the truncation inequality and the lower bound for a nearly
effective class hold on one prescribed open before choosing the sites.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

/-- Height functions on the rational interior of a fixed pair. -/
structure Datum where
  Point : Type
  generic : Filter Point
  canonical : Point → ℝ
  count : Point → ℝ
  ample : Point → ℝ

/-- Quantify only over the fixed pairs specified by the geometric input. -/
def Truncated (pairs : Datum → Prop) := ∀ Y, pairs Y → ∀ η : ℚ, 0 < η →
  ∃ C : ℝ, ∀ᶠ x in Y.generic, Y.canonical x ≤ Y.count x + (η : ℝ) * Y.ample x + C

/-- The height of each comparison class is read on the final model.
The last field is the section estimate for a pseudo-effective class
perturbed by a positive rational multiple of the ample class. -/
structure Heights (pairs : Datum → Prop) (I : Type*) where
  Y : Datum
  allowed : pairs Y
  num : Numerical I
  height : Y.Point → I → ℝ
  lower : ∀ (s : Finset I) (w : I → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
    (∑ i ∈ s, w i • num.cls i) ∈ num.eff → ∀ η : ℚ, 0 < η →
      ∃ C : ℝ, ∀ᶠ x in Y.generic,
        -(η : ℝ) * Y.ample x - C ≤ ∑ i ∈ s, w i * height x i

variable {I : Type*} {pairs : Datum → Prop}

theorem one_large (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (z : I → ℝ) {m : ℝ} (h : m ≤ ∑ i ∈ s, w i * z i) :
    ∃ i, m ≤ z i := by
  have hn : s.Nonempty := by
    by_contra! he
    simp [he] at hs
  obtain ⟨i,_,hi⟩ := s.exists_max_image z hn
  refine ⟨i,h.trans ?_⟩
  calc
    _ ≤ ∑ j ∈ s, w j * z i := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw j hj)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem Heights.common [Finite I] (H : Heights pairs I) (hv : Truncated pairs)
    (h : ∀ d ∈ H.num.ray, ¬∀ i, d i < 0) (η : ℚ) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ x in H.Y.generic,
      H.Y.canonical x ≤ H.Y.count x + (η : ℝ) * H.Y.ample x + C ∧
      ∃ i, -(η : ℝ) * H.Y.ample x - C ≤ H.height x i := by
  obtain ⟨s,w,hw,hs,hm⟩ := H.num.comparison h
  obtain ⟨A,ha⟩ := hv H.Y H.allowed η he
  obtain ⟨B,hb⟩ := H.lower s w hw hs hm η he
  refine ⟨max A B,?_⟩
  filter_upwards [ha,hb] with x hx hy
  exact ⟨hx.trans (add_le_add_right (le_max_left _ _) _),
    one_large s w hw hs _ ((sub_le_sub_left (le_max_right A B) _).trans hy)⟩

end BoxMoments.Geometry
