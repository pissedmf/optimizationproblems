module

public import BoxMoments.Surface.Family
public import Mathlib.Logic.Equiv.Fintype

/-!
# The eleven boundary components of the resolved pencils

The infinity plane, the four lines and the six intersection points
are indexed by the subsets of size zero, one and two. At a generic
boundary component put s equal to the inverse local parameter. After a
permutation use coordinates s, t or st, u or su and minus their sum.
The indices in the subset are precisely the coordinates with no pole.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Surface.Boundary

abbrev Label := {S : Finset (Fin 4) // S.card ≤ 2}

def infinity : Label := ⟨∅,by simp⟩

def size (A : Label) : Fin 3 := ⟨A.val.card,by have := A.property; omega⟩

def fixed (e : Fin 3) : Finset (Fin 4) :=
  if e = 0 then ∅ else if e = 1 then {1} else {1,2}

theorem card_fixed : ∀ e : Fin 3, (fixed e).card = e.val := by decide

def reorder (A : Label) : Equiv.Perm (Fin 4) :=
  Equiv.extendSubtype (Finset.equivOfCardEq
    (show A.val.card = (fixed (size A)).card from (card_fixed (size A)).symm))

theorem reorders (A : Label) (i : Fin 4) :
    reorder A i ∈ fixed (size A) ↔ i ∈ A.val := by
  exact ⟨fun h => by_contra fun hn => Equiv.extendSubtype_not_mem _ i hn h,
    Equiv.extendSubtype_mem _ i⟩

abbrev R := MvPolynomial (Fin 2) ℂ

def entry (e : Fin 3) (i : Fin 2) : R[X] :=
  if i.val < e.val then C (MvPolynomial.X i) else C (MvPolynomial.X i)*X

def row (e : Fin 3) : Fin 4 → R[X] :=
  ![X,entry e 0,entry e 1,-(X+entry e 0+entry e 1)]

def chart (A : Label) : Fin 4 → R[X] := row (size A) ∘ reorder A

theorem hyperplane (A : Label) : ∑ i, chart A i = 0 := by
  unfold chart
  rw [Function.comp_def,Equiv.sum_comp,Fin.sum_univ_four]
  simp [row]

theorem entry_le (e : Fin 3) (i : Fin 2) : (entry e i).natDegree ≤ 1 := by
  unfold entry
  split
  · simp
  exact (natDegree_C_mul_le _ _).trans natDegree_X.le

theorem last (e : Fin 3) : (row e 3).natDegree = 1 := by
  change (-(X+entry e 0+entry e 1)).natDegree = _
  rw [natDegree_neg]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le natDegree_X.le (entry_le e _)) (entry_le e _))
  intro hh
  have h := congrArg (MvPolynomial.eval fun _ => (0 : ℂ)) hh
  unfold entry at h
  split_ifs at h <;> simp at h

theorem pole_row (e : Fin 3) (i : Fin 4) :
    (row e i).natDegree = if i ∈ fixed e then 0 else 1 := by
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
    rfl|rfl|rfl|rfl
  · rw [ite_eq_right ((show ∀ e, 0 ∉ fixed e by decide) e)]
    exact natDegree_X
  · change (entry e 0).natDegree = _
    simp only [show 1 ∈ fixed e ↔ (0 : Fin 2).val < e.val from
      (show ∀ e, 1 ∈ fixed e ↔ (0 : Fin 2).val < e.val by decide) e]
    unfold entry
    split
    · exact natDegree_C _
    · exact natDegree_C_mul_X _ (MvPolynomial.X_ne_zero _)
  · change (entry e 1).natDegree = _
    simp only [show 2 ∈ fixed e ↔ (1 : Fin 2).val < e.val from
      (show ∀ e, 2 ∈ fixed e ↔ (1 : Fin 2).val < e.val by decide) e]
    unfold entry
    split
    · exact natDegree_C _
    · exact natDegree_C_mul_X _ (MvPolynomial.X_ne_zero _)
  · rw [last,ite_eq_right ((show ∀ e, 3 ∉ fixed e by decide) e)]

theorem pole (A : Label) (i : Fin 4) :
    (chart A i).natDegree = if i ∈ A.val then 0 else 1 := by
  simp only [chart,Function.comp_apply,pole_row,reorders]

theorem pole_sum (A : Label) : (∑ i, (chart A i).natDegree) = 4-A.val.card := by
  have h (i) : (chart A i).natDegree = if i ∉ A.val then 1 else 0 := by
    rw [pole,ite_not]
  simp_rw [h]
  rw [← sum_filter]
  have he : univ.filter (fun i => i ∉ A.val) = A.valᶜ := by ext; simp
  rw [he,sum_const,smul_eq_mul,mul_one,card_compl,Fintype.card_fin]

end BoxMoments.Surface.Boundary
