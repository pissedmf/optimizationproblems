module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Integral elimination without choosing a minor

Write d u as q y plus a linear combination of columns R. A pivot
replaces each column by a multiple minus a multiple of the pivot
column. It kills the selected row, empties one column and keeps the
identity for u. This needs at most the number of columns many steps.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

variable {κ : Type*} [Fintype κ]

abbrev Row (κ : Type*) := κ → ℤ

def Small (B : ℕ) (a : Row κ) := ∀ j, (a j).natAbs ≤ B

variable {B C : ℕ} {q d : ℤ} {u y a : Row κ} {R : κ → Row κ}

theorem dot_bound (ha : Small B a) (hu : Small C u) :
    (a ⬝ᵥ u).natAbs ≤ Fintype.card κ * B * C := by
  calc
    _ ≤ ∑ j, (a j * u j).natAbs := Int.natAbs_sum_le ..
    _ ≤ ∑ _j : κ, B * C :=
      sum_le_sum fun j _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha j) (hu j)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_assoc]

def expansion (R : κ → Row κ) (u : Row κ) : Row κ := ∑ j, u j • R j

theorem test (a : Row κ) (R : κ → Row κ) (u : Row κ) :
    a ⬝ᵥ expansion R u = ∑ j, u j * (a ⬝ᵥ R j) := by
  simp only [expansion,dotProduct_sum,dotProduct_smul,smul_eq_mul]

/-- Conservation of the original functional on every test row. -/
def Preserves (q : ℤ) (u : Row κ) (d : ℤ) (y : Row κ) (R : κ → Row κ) :=
  ∀ w : Row κ, d * (w ⬝ᵥ u) = q * (w ⬝ᵥ y) + w ⬝ᵥ expansion R u

def pivot (R : κ → Row κ) (a : Row κ) (j k : κ) :=
  (a ⬝ᵥ R j) • R k - (a ⬝ᵥ R k) • R j

theorem Preserves.pivot_step (h : Preserves q u d y R) (j : κ) (ha : q ∣ a ⬝ᵥ u) :
    ∃ y' : Row κ, Preserves q u ((a ⬝ᵥ R j)*d) y' (pivot R a j) := by
  obtain ⟨z,hz⟩ := ha
  refine ⟨(a ⬝ᵥ R j) • y + (d*z - (a ⬝ᵥ y)) • R j,fun w => ?_⟩
  have he : w ⬝ᵥ expansion (pivot R a j) u =
      (a ⬝ᵥ R j) * (w ⬝ᵥ expansion R u) - (w ⬝ᵥ R j) * (a ⬝ᵥ expansion R u) := by
    simp only [test,pivot,dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hw := h w
  have hb := h a
  rw [hz] at hb
  rw [he,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  linear_combination (a ⬝ᵥ R j) * hw - (w ⬝ᵥ R j) * hb

theorem pivot_zero (R : κ → Row κ) (a : Row κ) (j : κ) : pivot R a j j = 0 :=
  sub_self _

theorem pivot_empty (j k : κ) (h : R k = 0) : pivot R a j k = 0 := by
  simp [pivot,h]

theorem pivot_bound (ha : Small B a) (hR : ∀ i, Small C (R i)) (j k : κ) :
    Small (2 * (Fintype.card κ * B) * C ^ 2) (pivot R a j k) := by
  intro i
  simp only [pivot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (dot_bound ha (hR j)) (hR k i))
    (Nat.mul_le_mul (dot_bound ha (hR k)) (hR j i))).trans (le_of_eq (by ring))

end BoxMoments.Modulus
