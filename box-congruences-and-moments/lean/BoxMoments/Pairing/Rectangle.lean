module

public import BoxMoments.Analysis.Edges

/-!
# From a restricted profile to a collision estimate

The pair of first-list labels determines the pair of second-list labels
and conversely. This condition permits parallel and crossed matches at
different primes. All labels need only be defined on actual inputs.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {α β ι κ γ : Type*}

abbrev Quad (α β : Type*) := (α × β) × (α × β)

def left (f : α → ι) (e : Quad α β) := (f e.1.1, f e.2.1)

def right (g : β → κ) (e : Quad α β) := (g e.1.2, g e.2.2)

def code (f : α → ι) (g : β → κ) (e : Quad α β) := (left f e, right g e)

def Matched (E : Finset (Quad α β)) (f : α → ι) (g : β → κ) :=
  ∀ e ∈ E, ∀ e' ∈ E, left f e = left f e' ↔ right g e = right g e'

variable [DecidableEq ι] [DecidableEq κ]
  {E : Finset (Quad α β)} {f : α → ι} {g : β → κ}

theorem Matched.injections (h : Matched E f g) :
    Set.InjOn Prod.fst (E.image (code f g) : Set ((ι × ι) × (κ × κ))) ∧ Set.InjOn Prod.snd (E.image (code f g) : Set ((ι × ι) × (κ × κ))) := by
  constructor
  · intro u hu v hv he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact Prod.ext he ((h _ he' _ ha).mp he)
  · intro u hu v hv he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact Prod.ext ((h _ he' _ ha).mpr he) he

def region (V : Finset (α × β)) (f : α → ι) (g : β → κ) (i : ι) (j : κ) :=
  fibre V (Prod.map f g) (i,j)

variable [DecidableEq γ] [Fintype γ]
  {V : Finset (α × β)} {s : Finset α} {t : Finset β}
  {z : α × β → γ} {w : α → ℂ} {v : β → ℂ} {K : ℝ}

def Restricted (s : Finset α) (t : Finset β) (V : Finset (α × β))
    (z : α × β → γ) (f : α → ι) (g : β → κ) (w : α → ℂ) (v : β → ℂ) (K : ℝ) :=
  ∀ i j, twoNorm univ (profile (region V f g i j) z (absolute (pairWeight w v))) ≤
    K * (twoNorm (fibre s f i) w * twoNorm (fibre t g j) v)

theorem fixed_block (h : E ⊆ equalPairs V z) (hb : Restricted s t V z f g w v K)
    (a : (ι × ι) × (κ × κ)) :
    cross (fibre E (code f g) a) (pairWeight w v) (pairWeight w v) ≤
      K^2 * ((twoNorm (fibre s f a.1.1) w * twoNorm (fibre t g a.2.1) v) *
        (twoNorm (fibre s f a.1.2) w * twoNorm (fibre t g a.2.2) v)) := by
  have hmem (e : Quad α β) (he : e ∈ fibre E (code f g) a) :
      e.1 ∈ region V f g a.1.1 a.2.1 ∧ e.2 ∈ region V f g a.1.2 a.2.2 ∧ z e.1 = z e.2 := by
    obtain ⟨he,eq⟩ := mem_filter.mp he
    obtain ⟨⟨hs,ht⟩,hz⟩ := mem_equalPairs.mp (h he)
    subst a
    exact ⟨mem_filter.mpr ⟨hs,rfl⟩,mem_filter.mpr ⟨ht,rfl⟩,hz⟩
  refine (cross_bound z z _ _ (fun e he => (hmem e he).1)
    (fun e he => (hmem e he).2.1) (fun e he => (hmem e he).2.2)).trans ?_
  refine (mul_le_mul (hb _ _) (hb _ _) (twoNorm_nonneg _ _)
    ((twoNorm_nonneg _ _).trans (hb _ _))).trans_eq ?_
  ring

/-- The four restricted norms in (10.4) recombine without a class-count loss. -/
theorem matched_bound (h : E ⊆ equalPairs V z) (hm : Matched E f g)
    (hb : Restricted s t V z f g w v K) :
    cross E (pairWeight w v) (pairWeight w v) ≤ K^2 * (mass s w * mass t v) := by
  have hsplit : cross E (pairWeight w v) (pairWeight w v) =
      ∑ a ∈ E.image (code f g), cross (fibre E (code f g) a) (pairWeight w v) (pairWeight w v) :=
    (sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem (code f g) he) _).symm
  rw [hsplit]
  refine (sum_le_sum (fun a _ => fixed_block h hb a)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (rectangle hm.injections.1 hm.injections.2 s t f g w v) (sq_nonneg _)

end BoxMoments.Pairing
