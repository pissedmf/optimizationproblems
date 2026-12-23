module

public import BoxMoments.Poles.Divisor

/-!
# Effective divisors and the lengths of the conditions on a curve

The support of a divisor indexes the distinct contact points. Conditions
at a point are indexed by the coefficients below its multiplicity, so the
entire index set has cardinality equal to the degree, including for zero.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.MapSpaces

open Poles Curve

variable {α : Type*} (D : α →₀ ℕ)

def deg : (α →₀ ℕ) →+ ℕ where
  toFun := Curve.degree
  map_zero' := by simp [degree]
  map_add' _ _ := Finsupp.sum_add_index' (h := fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)

theorem scaled (e : ℕ) : degree (e • D) = e * degree D := by
  change deg (e • D) = e * deg D
  rw [map_nsmul,smul_eq_mul]

theorem full {s : Finset α} (hs : D.support ⊆ s) : degree D = ∑ p ∈ s, D p :=
  D.sum_of_support_subset hs (fun _ m => m) (fun _ _ => rfl)

theorem fixed {D E : α →₀ ℕ} (h : D ≤ E) (he : degree D = degree E) : D = E := by
  classical
  ext p
  let s := insert p (D.support ∪ E.support)
  have hD : D.support ⊆ s := subset_union_left.trans (subset_insert _ _)
  have hE : E.support ⊆ s := subset_union_right.trans (subset_insert _ _)
  rw [full D hD,full E hE] at he
  exact (sum_eq_sum_iff_of_le (fun q _ => h q)).mp he p (mem_insert_self _ _)

def marks : Fin D.support.card ↪ α :=
  D.support.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem marked (i) : marks D i ∈ D.support := (D.support.equivFin.symm i).property

theorem marked_pos (i) : 0 < D (marks D i) :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (marked D i))

theorem sum_marks {R : Type*} [AddCommMonoid R] (f : α → R) :
    ∑ i, f (marks D i) = ∑ p ∈ D.support, f p := by
  rw [← sum_attach D.support f]
  exact Equiv.sum_comp D.support.equivFin.symm (fun i => f i.val)

theorem total : ∑ i, D (marks D i) = degree D := sum_marks D D

abbrev Coeffs := Σ i : Fin D.support.card, Fin (D (marks D i))

theorem count : Fintype.card (Coeffs D) = degree D := by
  simp only [Coeffs,Fintype.card_sigma,Fintype.card_fin,total]

def enumerate : Coeffs D ≃ Fin (degree D) := Fintype.equivFinOfCardEq (count D)

end BoxMoments.MapSpaces
