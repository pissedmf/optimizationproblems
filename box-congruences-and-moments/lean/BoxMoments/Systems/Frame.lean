module

public import Mathlib.Data.Int.NatAbs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import BoxMoments.Systems.Square

/-!
# Integral equations of a span

Complete a maximal collection of site vectors to a nonsingular square
matrix. The columns of the adjugate indexed by the added rows vanish
on every site vector. Both the determinant and these equations have
the elementary permutation bound.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace BoxMoments.Systems

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def bound (κ : Type*) [Fintype κ] (B : ℕ) :=
  (Fintype.card κ).factorial * B ^ Fintype.card κ

theorem det_bound {B : ℕ} {A : Matrix κ κ ℤ} (h : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ bound κ B := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm κ, B ^ Fintype.card κ := by
      refine sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, A (σ i) i) ≤ _
      rw [map_prod]
      simpa using prod_le_prod (s := univ) (fun i _ => h (σ i) i)
    _ = _ := by simp [bound,Fintype.card_perm]

theorem adj_bound {B : ℕ} (hB : 1 ≤ B) {A : Matrix κ κ ℤ}
    (h : ∀ i j, (A i j).natAbs ≤ B) (i j : κ) :
    (A.adjugate i j).natAbs ≤ bound κ B := by
  rw [adjugate_apply]
  apply det_bound
  intro a b
  by_cases ha : a = j
  · subst a
    rw [updateRow_self,Pi.single_apply]
    split <;> simp_all only [Int.natAbs_one, Int.natAbs_zero, Nat.zero_le]
  rw [updateRow_ne ha]
  exact h _ _

structure Frame (s : Set (κ → ℤ)) (B : ℕ) where
  A : Matrix κ κ ℤ
  rows : Finset κ
  det : A.det ≠ 0
  small : ∀ i j, (A i j).natAbs ≤ B
  site : ∀ i ∈ rows, A i ∈ s
  vanish : ∀ i ∉ rows, ∀ v ∈ s, ∑ j, v j * A.adjugate j i = 0

theorem frame {B : ℕ} (hB : 1 ≤ B) (s : Set (κ → ℤ))
    (h : ∀ v ∈ s, ∀ j, (v j).natAbs ≤ B) : Nonempty (Frame s B) := by
  classical
  let P (m : ℕ) := ∃ (A : Matrix κ κ ℤ) (I : Finset κ), I.card = m ∧ A.det ≠ 0 ∧
    (∀ i j, (A i j).natAbs ≤ B) ∧ ∀ i ∈ I, A i ∈ s
  have h0 : P 0 := by
    refine ⟨1,∅,rfl,by simp,?_,by simp⟩
    intro i j
    rw [Matrix.one_apply]
    split <;> simp_all only [Int.natAbs_one, Int.natAbs_zero, Nat.zero_le]
  obtain ⟨A,I,hI,hd,hA,hS⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card κ)) h0
  refine ⟨⟨A,I,hd,hA,hS,?_⟩⟩
  intro i hi v hv
  have hdet : (A.updateRow i v).det = 0 := by
    by_contra hn
    apply Nat.findGreatest_is_greatest (P := P) (n := Fintype.card κ)
      (show Nat.findGreatest P (Fintype.card κ) < (insert i I).card by
        rw [card_insert_of_notMem hi,hI]; omega) (card_le_univ _)
    refine ⟨_,_,rfl,hn,?_,?_⟩
    · intro j k
      by_cases hj : j = i
      · subst j
        rw [updateRow_self]
        exact h v hv k
      rw [updateRow_ne hj]
      exact hA j k
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [updateRow_self]
        exact hv
      rw [updateRow_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hS j hj
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,
    mulVec,dotProduct] at hdet
  simpa only [transpose_apply, mul_comm] using hdet

end BoxMoments.Systems
