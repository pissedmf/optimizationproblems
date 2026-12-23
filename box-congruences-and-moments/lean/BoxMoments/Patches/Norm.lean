module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coefficient estimates for products of linear factors

The same argument works at the real and finite places. The factor per
addition is two for ordinary absolute value and one at a finite place.
-/

@[expose] public section

noncomputable section

open Finset Polynomial IsAbsoluteValue

namespace BoxMoments.Patch

def affine (a r : ℚ) : ℚ[X] := C a + C r * X

def Bounded (v : ℚ → ℚ) (P : ℚ[X]) (B : ℚ) : Prop := ∀ i, v (P.coeff i) ≤ B

structure Addition (v : ℚ → ℚ) (k : ℚ) : Prop where
  one : 1 ≤ k
  bound : ∀ x y B, v x ≤ B → v y ≤ B → v (x+y) ≤ k*B

theorem real_addition : Addition abs 2 :=
  ⟨by norm_num, fun x y B hx hy => (abs_add_le x y).trans (by linarith)⟩

theorem local_addition (p : ℕ) [Fact p.Prime] : Addition (padicNorm p) 1 :=
  ⟨le_rfl, fun _ _ _ hx hy => by rw [one_mul]; exact padicNorm.nonarchimedean.trans (max_le hx hy)⟩

namespace Bounded

variable {v : ℚ → ℚ} [IsAbsoluteValue v] {k B L a r : ℚ} {P : ℚ[X]}

omit [IsAbsoluteValue v] in
theorem weaken (h : Bounded v P B) (hl : B ≤ L) : Bounded v P L :=
  fun i => (h i).trans hl

theorem nonneg (h : Bounded v P B) : 0 ≤ B := (abv_nonneg v _).trans (h 0)

theorem one (v : ℚ → ℚ) [IsAbsoluteValue v] : Bounded v 1 1 := by
  intro i
  rw [coeff_one]
  split
  · exact (abv_one _).le
  · rw [abv_zero v]
    exact zero_le_one

theorem scale (h : Bounded v P B) (t : ℚ) : Bounded v (C t * P) (v t * B) := by
  intro i
  rw [coeff_C_mul, abv_mul v]
  exact mul_le_mul_of_nonneg_left (h i) (abv_nonneg _ _)

theorem by_X (h : Bounded v P B) : Bounded v (X * P) B := by
  rintro (_ | i)
  · rw [coeff_X_mul_zero, abv_zero v]
    exact h.nonneg
  · rw [coeff_X_mul]
    exact h i

omit [IsAbsoluteValue v] in
theorem add {Q : ℚ[X]} (h : Bounded v P B) (h' : Bounded v Q B)
    (hk : Addition v k) : Bounded v (P+Q) (k*B) := by
  intro i
  rw [coeff_add]
  exact hk.bound _ _ _ (h i) (h' i)

theorem linear (h : Bounded v P B) (hk : Addition v k) (ha : v a ≤ L) (hr : v r ≤ L) :
    Bounded v (affine a r * P) (k * (L*B)) := by
  rw [affine, add_mul, mul_assoc]
  exact ((h.scale a).weaken (mul_le_mul_of_nonneg_right ha h.nonneg)).add
    ((h.by_X.scale r).weaken (mul_le_mul_of_nonneg_right hr h.nonneg)) hk

theorem sum {ι : Type*} (hk : Addition v k) (hB : 0 ≤ B) (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, Bounded v (f i) B) :
    Bounded v (∑ i ∈ s, f i) (k^s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [sum_empty, coeff_zero, abv_zero v, card_empty, pow_zero, one_mul]
    exact hB
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact ((hf i (mem_insert_self _ _)).weaken
      (le_mul_of_one_le_left hB (one_le_pow₀ hk.one))).add
      (ih fun j hj => hf _ (mem_insert_of_mem hj)) hk

theorem divisor_product {ι : Type*} (hk : Addition v k) (s : Finset ι)
    (w : ι → ℚ) (d : ι → ℚ) (hL : ∀ i ∈ s, v (a-w i) ≤ d i)
    (hr : ∀ i ∈ s, v r ≤ d i) (x : ℚ) :
    Bounded v ((∏ i ∈ s, Lagrange.basisDivisor x (w i)).comp (affine a r))
      (k^s.card * ∏ i ∈ s, d i / v (x-w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one v
  | @insert i s hi ih =>
    have h := ih (fun j hj => hL j (mem_insert_of_mem hj)) (fun j hj => hr j (mem_insert_of_mem hj))
    rw [prod_insert hi, card_insert_of_notMem hi, prod_insert hi, mul_comp,
      Lagrange.basisDivisor, mul_comp, C_comp, sub_comp, X_comp, C_comp, mul_assoc]
    have he : affine a r - C (w i) = affine (a-w i) r := by rw [affine,affine,map_sub]; ring
    rw [he]
    refine ((h.linear hk (hL _ (mem_insert_self _ _)) (hr _ (mem_insert_self _ _))).scale
      (x - w i)⁻¹).weaken ?_
    rw [abv_inv v, pow_succ, div_eq_mul_inv]
    exact le_of_eq (by ring)

end Bounded

end BoxMoments.Patch
