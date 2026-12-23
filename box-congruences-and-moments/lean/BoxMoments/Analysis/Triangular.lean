module

public import BoxMoments.Analysis.Partition
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Recombining triangular labels

We work with unnormalized finite measures. The event is an arbitrary
subset of the product. No independence after conditioning is needed.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β ι : Type*} {n : ℕ}

/-- Labels read on the individual coordinates. -/
def labelVec (l : ι → α → β) (x : ι → α) (i : ι) := l i (x i)

/-- On the event, agreement at all later inputs determines the label. -/
def Triangular (E : Finset (Fin n → α)) (l : Fin n → α → β) : Prop :=
  ∀ i, ∀ x ∈ E, ∀ y ∈ E, (∀ j, i < j → x j = y j) → l i (x i) = l i (y i)

theorem sum_box_cons (s : Fin (n+1) → Finset α) (f : (Fin (n+1) → α) → ℝ) :
    ∑ x ∈ box s, f x = ∑ u ∈ box (Fin.tail s), ∑ a ∈ s 0, f (Fin.cons a u) := by
  have he : box s = (s 0 ×ˢ box (Fin.tail s)).map
      (Fin.consEquiv (fun _ : Fin (n+1) => α)).toEmbedding := by
    simpa [box] using filter_piFinset_eq_map_consEquiv s (fun _ => True)
  rw [he, sum_map, sum_product, sum_comm]
  rfl

theorem mass_mono {s t : Finset α} (h : s ⊆ t) (w : α → ℂ) : mass s w ≤ mass t w :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem mass_disjoint [DecidableEq α] (t : Finset β) (g : β → Finset α)
    (s : Finset α) (w : α → ℂ) (h : (t : Set β).PairwiseDisjoint g)
    (hs : ∀ b ∈ t, g b ⊆ s) : ∑ b ∈ t, mass (g b) w ≤ mass s w := by
  unfold mass
  rw [← sum_biUnion h]
  exact mass_mono (biUnion_subset.mpr hs) w

theorem mass_rect (E : Finset (Fin (n+1) → α)) (w : Fin (n+1) → α → ℂ)
    (s : Finset α) (t : Finset (Fin n → α))
    (h : ∀ x ∈ E, x 0 ∈ s ∧ Fin.tail x ∈ t) :
    mass E (tensor w) ≤ mass s (w 0) * mass t (tensor (Fin.tail w)) := by
  let e := (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm.toEmbedding
  let f (p : α × (Fin n → α)) := w 0 p.1 * tensor (Fin.tail w) p.2
  have hh : E.map e ⊆ s ×ˢ t := by
    intro p hp
    rcases mem_map.mp hp with ⟨x, hx, rfl⟩
    exact mem_product.mpr (h x hx)
  calc
    _ = mass (E.map e) f := by
      rw [mass, mass, sum_map]
      refine sum_congr rfl fun x _ => ?_
      rw [tensor, Fin.prod_univ_succ]
      rfl
    _ ≤ mass (s ×ˢ t) f := mass_mono hh f
    _ = _ := by
      simp only [mass, sum_product, f, norm_mul, mul_pow, sum_mul_sum]

namespace Triangular

variable [DecidableEq α] [DecidableEq β] {E : Finset (Fin (n+1) → α)}
  {l : Fin (n+1) → α → β}

/-- Forget the first input. -/
def project (E : Finset (Fin (n+1) → α)) : Finset (Fin n → α) :=
  E.image (fun x => Fin.tail x)

omit [DecidableEq β] in
theorem tail (h : Triangular E l) : Triangular (project E) (Fin.tail l) := by
  intro i x hx y hy he
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases mem_image.mp hy with ⟨b, hb, rfl⟩
  refine h i.succ a ha b hb fun j hj => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.succ_pos i).trans hj))
  exact he _ (Fin.succ_lt_succ_iff.mp hj)

omit [DecidableEq α] [DecidableEq β] in
theorem head_eq (h : Triangular E l) {x y : Fin (n+1) → α}
    (hx : x ∈ E) (hy : y ∈ E) (he : Fin.tail x = Fin.tail y) : l 0 (x 0) = l 0 (y 0) := by
  refine h 0 x hx y hy fun j hj => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hj)
  exact congrFun he j

/-- Tail set associated to the head label b and a fixed tail label u. -/
def row (E : Finset (Fin (n+1) → α)) (l : Fin (n+1) → α → β) (u : Fin n → β)
    (b : β) : Finset (Fin n → α) := project (fibre E (labelVec l) (Fin.cons b u))

theorem row_subset (E : Finset (Fin (n+1) → α)) (l : Fin (n+1) → α → β)
    (u : Fin n → β) (b : β) :
    row E l u b ⊆ fibre (project E) (labelVec (Fin.tail l)) u := by
  intro y hy
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩
  rcases mem_filter.mp hx with ⟨hx, h⟩
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx, ?_⟩
  change Fin.tail (labelVec l x) = u
  rw [h, Fin.tail_cons]

theorem rows_disjoint (h : Triangular E l) (u : Fin n → β) (t : Finset β) :
    (t : Set β).PairwiseDisjoint (row E l u) := by
  intro b _ c _ hbc
  apply disjoint_left.mpr
  intro z hz hz'
  rcases mem_image.mp hz with ⟨x, hx, xe⟩
  rcases mem_image.mp hz' with ⟨y, hy, ye⟩
  rcases mem_filter.mp hx with ⟨hx, xeq⟩
  rcases mem_filter.mp hy with ⟨hy, yeq⟩
  have hh : labelVec l x 0 = labelVec l y 0 := h.head_eq hx hy (xe.trans ye.symm)
  rw [xeq, yeq, Fin.cons_zero, Fin.cons_zero] at hh
  exact hbc hh

/-- A single Cauchy step of the label elimination. -/
theorem eliminate (h : Triangular E l) (s : Finset α) (hs : ∀ x ∈ E, x 0 ∈ s)
    (w : Fin (n+1) → α → ℂ) (t : Finset β) (u : Fin n → β) :
    ∑ b ∈ t, √(mass (fibre E (labelVec l) (Fin.cons b u)) (tensor w)) ≤
      √(mass s (w 0)) *
        √(mass (fibre (project E) (labelVec (Fin.tail l)) u) (tensor (Fin.tail w))) := by
  let a (b : β) := mass (fibre s (l 0) b) (w 0)
  let d (b : β) := mass (row E l u b) (tensor (Fin.tail w))
  have ha : ∑ b ∈ t, a b ≤ mass s (w 0) := by
    refine mass_disjoint t _ s _ ?_ (fun _ _ => filter_subset _ _)
    intro b _ c _ hbc
    exact disjoint_left.mpr fun x hx hy => hbc ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hd : ∑ b ∈ t, d b ≤
      mass (fibre (project E) (labelVec (Fin.tail l)) u) (tensor (Fin.tail w)) :=
    mass_disjoint t _ _ _ (h.rows_disjoint u t) (fun b _ => row_subset _ _ _ b)
  calc
    _ ≤ ∑ b ∈ t, √(a b) * √(d b) := by
      refine sum_le_sum fun b _ => ?_
      rw [← Real.sqrt_mul (show 0 ≤ a b from mass_nonneg _ _)]
      apply Real.sqrt_le_sqrt
      refine mass_rect _ w _ _ fun x hx => ⟨?_, mem_image_of_mem _ hx⟩
      rcases mem_filter.mp hx with ⟨hx, he⟩
      exact mem_filter.mpr ⟨hs x hx, by simpa [labelVec] using congrFun he 0⟩
    _ ≤ √(∑ b ∈ t, a b) * √(∑ b ∈ t, d b) :=
      Real.sum_sqrt_mul_sqrt_le t (fun _ => mass_nonneg _ _) (fun _ => mass_nonneg _ _)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Triangular

/-- Unnormalized form of the first assertion of Lemma 8.2. -/
theorem triangular_mass [DecidableEq β] (s : Fin n → Finset α) (t : Fin n → Finset β)
    (E : Finset (Fin n → α)) (l : Fin n → α → β) (w : Fin n → α → ℂ)
    (hs : E ⊆ box s) (h : Triangular E l) :
    ∑ b ∈ box t, √(mass (fibre E (labelVec l) b) (tensor w)) ≤ √(weightMass s w) := by
  classical
  induction n with
  | zero =>
    refine (sum_le_card_nsmul _ _ (√(weightMass s w)) (fun b _ => Real.sqrt_le_sqrt ?_)).trans ?_
    · rw [← tensor_mass]
      exact mass_mono ((filter_subset _ _).trans hs) _
    · simp [card_box]
  | succ n ih =>
    have htail : Triangular.project E ⊆ box (Fin.tail s) := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact mem_box.mpr fun i => mem_box.mp (hs hx) i.succ
    have hi := ih (Fin.tail s) (Fin.tail t) _ _ (Fin.tail w) htail h.tail
    rw [sum_box_cons]
    refine (sum_le_sum fun u _ => h.eliminate (s 0) (fun x hx => mem_box.mp (hs hx) 0)
      w (t 0) u).trans ?_
    rw [← mul_sum, weightMass, Fin.prod_univ_succ, Real.sqrt_mul (mass_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)

end BoxMoments
