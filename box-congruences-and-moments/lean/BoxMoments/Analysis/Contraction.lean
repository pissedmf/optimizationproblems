module

public import BoxMoments.Analysis.Graph

/-!
# Contracting a profile before the last input

A group of inputs can be replaced by its whole absolute profile.
Restrictions on the joint tuples are retained as a set of occupied pairs.
For matched labels one then only pays for multiplicities inside a cell.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β γ δ ι κ : Type*} [DecidableEq γ] [Fintype γ]
  [DecidableEq δ] [DecidableEq ι]

theorem profNorm_push {E : Finset α} {T : Finset δ} {g : α → δ} {z : α → γ}
    {f : δ → γ} {w : α → ℂ} {v : δ → ℂ} (hg : ∀ x ∈ E, g x ∈ T)
    (he : ∀ x ∈ E, z x = f (g x)) (hw : ∀ u ∈ T, (∑ x ∈ fibre E g u, ‖w x‖) ≤ ‖v u‖) :
    profNorm E z w ≤ profNorm T f v := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_profile_absolute,norm_profile_absolute]
  have hm : ∀ x ∈ fibre E z t, g x ∈ fibre T f t := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hg x hx,(he x hx).symm.trans ht⟩
  rw [← sum_fiberwise_of_maps_to hm]
  exact sum_le_sum fun u hu => le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun _ _ _ => norm_nonneg _)) (hw u (mem_filter.mp hu).1)

theorem contract_left {E : Finset α} {S : Finset β} {g : α → β × ι} {z : α → γ}
    {f : δ × ι → γ} {w : α → ℂ} {u : β → ℂ} {v : ι → ℂ} (a : β → δ)
    (hi : Set.InjOn g E) (hg : ∀ x ∈ E, (g x).1 ∈ S)
    (he : ∀ x ∈ E, z x = f (a (g x).1, (g x).2))
    (hw : ∀ x ∈ E, w x = u (g x).1 * v (g x).2) :
    profNorm E z w ≤ profNorm (E.image (fun x => (a (g x).1, (g x).2))) f
      (pairWeight (profile S a (absolute u)) v) := by
  classical
  let b (x : α) := (a (g x).1, (g x).2)
  refine profNorm_push (g := b) (fun _ hx => mem_image_of_mem _ hx) he ?_
  rintro ⟨d,i⟩ _
  rw [pairWeight,norm_mul,norm_profile_absolute,sum_mul]
  let U := fibre E b (d,i)
  have hs (x : α) (hx : x ∈ U) : a (g x).1 = d ∧ (g x).2 = i :=
    Prod.mk.inj (mem_filter.mp hx).2
  have hj : Set.InjOn (fun x => (g x).1) U := by
    intro x hx y hy heq
    exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (Prod.ext heq ((hs x hx).2.trans (hs y hy).2.symm))
  have hsub : U.image (fun x => (g x).1) ⊆ fibre S a d := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨hg x (mem_filter.mp hx).1,(hs x hx).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sum_image hj]
  exact le_of_eq (sum_congr rfl fun x hx => by
    rw [hw x (mem_filter.mp hx).1,norm_mul,(hs x hx).2])

variable [DecidableEq κ]

omit [DecidableEq δ] [DecidableEq ι] in
theorem matched_count {E : Finset (δ × ι)} {s : Finset δ} {t : Finset ι} {B : ℝ}
    {f : δ → κ} {g : ι → κ} (z : δ × ι → γ) (w : δ → ℂ) (v : ι → ℂ)
    (he : E ⊆ s ×ˢ t) (hm : ∀ e ∈ E, f e.1 = g e.2) (hb : 1 ≤ B)
    (hc : ∀ i j u, ((fibre (fibre E (Prod.map f g) (i,j)) z u).card : ℝ) ≤ B) :
    profNorm E z (pairWeight w v) ≤ B * (twoNorm s w * twoNorm t v) := by
  have hg : Sparse E f g 1 := by
    have hdiag (e : κ × κ) (h : e ∈ E.image (Prod.map f g)) : e.1 = e.2 := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact hm x hx
    simp only [Sparse,Nat.floor_one]
    exact ⟨matching_degree fun a ha b h' h => Prod.ext h
      ((hdiag _ ha).symm.trans (h.trans (hdiag _ h'))),
      matching_degree fun a ha b h' h => Prod.ext
        ((hdiag _ ha).trans (h.trans (hdiag _ h').symm)) h⟩
  rw [← mul_one B]
  apply graph_profile _ _ _ zero_le_one hg (zero_le_one.trans hb)
  intro i j
  rw [← pair_norm]
  exact profNorm_count z _ hb (hc i j) (graph_cell he i j)

end BoxMoments
