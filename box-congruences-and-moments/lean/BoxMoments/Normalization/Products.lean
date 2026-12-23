module

public import BoxMoments.Clustered.Exclusion

/-!
# Coordinates of the scaled embedding

Each monomial uses at most one scalar coordinate from each
block. Choosing the extra entry one means dropping that block,
as allowed by downward closure of the support. The coordinate
axes recover all entries of the original vector.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Normalization

open Scaling Dimension

variable {ι R A : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {n : ι → ℕ}
  [CommRing R] [CommRing A]

abbrev Products (Λ : Finset (ι → ℕ)) (n : ι → ℕ) :=
  Λ × (∀ i, Option (Fin (n i)))

def slot (y : Variables n → R) (i : ι) (j : Option (Fin (n i))) : R :=
  j.elim 1 (fun l => y ⟨i,l⟩)

def product (y : Variables n → R) (e : Products Λ n) :=
  ∏ i, slot y i (e.2 i) ^ e.1.val i

theorem map_product (f : R →+* A) (y : Variables n → R) (e : Products Λ n) :
    f (product y e) = product (f ∘ y) e := by
  rw [product,map_prod,product]
  refine prod_congr rfl fun i _ => ?_
  rw [map_pow]
  congr 1
  cases e.2 i <;> simp [slot]

variable [DecidableEq ι]

def axisIndex (hΛ : Path.Window Λ) (j : Variables n) : Products Λ n :=
  (⟨_,hΛ.axes j.1⟩,Function.update (fun _ => none) j.1 (some j.2))

theorem axis_product (hΛ : Path.Window Λ) (y : Variables n → R) (j : Variables n) :
    product y (axisIndex hΛ j) = y j := by
  obtain ⟨i,j⟩ := j
  rw [product,prod_eq_single_of_mem i (mem_univ _)]
  · simp [axisIndex,slot]
  intro l _ hl
  simp [axisIndex,Pi.single_eq_of_ne hl]

end BoxMoments.Normalization

namespace BoxMoments.Scaling.Scale

variable {L J : Type*} [Field L] {D : Scale L}

theorem prod_exact {I : Finset J} {x : J → L} {b : J → ℝ}
    (h : ∀ j ∈ I, D.Exact (x j) (b j)) :
    D.Exact (∏ j ∈ I, x j) (∑ j ∈ I, b j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact ⟨one_ne_zero,D.one,by rw [inv_one,neg_zero]; exact D.one⟩
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end BoxMoments.Scaling.Scale
