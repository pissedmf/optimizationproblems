module

public import BoxMoments.Analysis.Cover
public import BoxMoments.Analysis.Edges

/-!
# One refinement of a weighted two-input profile
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β γ ι κ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq ι] [DecidableEq κ]
  {s : Finset α} {t : Finset β} {E : Finset (α × β)} {A D : ℝ}

/-- These are the occupied edges. The graph need not be specified away
from the observed pairs. -/
def Sparse (E : Finset (α × β)) (f : α → ι) (g : β → κ) (D : ℝ) : Prop :=
  let F := E.image (Prod.map f g)
  DegreeLE F Prod.fst ⌊D⌋₊ ∧ DegreeLE F Prod.snd ⌊D⌋₊

theorem graph_profile (z : (α × β) → γ) (w : α → ℂ) (v : β → ℂ)
    {f : α → ι} {g : β → κ} (hd : 0 ≤ D) (hg : Sparse E f g D) (ha : 0 ≤ A)
    (h : ∀ i j, profNorm (fibre E (Prod.map f g) (i,j)) z (pairWeight w v) ≤
      A * (twoNorm (fibre s f i) w * twoNorm (fibre t g j) v)) :
    profNorm E z (pairWeight w v) ≤ A * D * (twoNorm s w * twoNorm t v) := by
  let F := E.image (Prod.map f g)
  have hm : ∀ e ∈ E, Prod.map f g e ∈ F := fun _ hx => mem_image_of_mem _ hx
  refine (twoNorm_split univ E z _ F hm (absolute (pairWeight w v))).trans ?_
  refine (sum_le_sum fun b _ => h b.1 b.2).trans ?_
  rw [← mul_sum,mul_assoc]
  have hp := mul_nonneg (twoNorm_nonneg s w) (twoNorm_nonneg t v)
  exact mul_le_mul_of_nonneg_left ((edge_norm hg.1 hg.2 s t f g w v).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le hd) hp)) ha

theorem graph_cell {f : α → ι} {g : β → κ} (he : E ⊆ s ×ˢ t) (i : ι) (j : κ) :
    fibre E (Prod.map f g) (i,j) ⊆ fibre s f i ×ˢ fibre t g j := by
  rw [← fibre_product]
  exact filter_subset_filter _ he

end BoxMoments
