module

public import BoxMoments.Cycles.Trace
public import BoxMoments.Analysis.Cover

/-!
# One parallel and two crossed matches

The first two labels of a triangle come from one copy and the last
from the opposite copy. The product of the two profile estimates
therefore separates as the product of two triangle sums.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset

variable {A B C T D : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype D] [DecidableEq D]

def side (U : A × B → ℝ) (V : A × C → ℝ) (W : B × C → ℝ)
    (x y : A × B × C) := U (x.1,x.2.1) * V (x.1,x.2.2) * W y.2

theorem join {E : Finset (T × T)} {z : T → D} {w : T → ℂ}
    {l : T → A × B × C} {pieces : (A × B × C) → (A × B × C) → Finset T}
    {U : A × B → ℝ} {V : A × C → ℝ} {W : B × C → ℝ} {K : ℝ}
    (he : ∀ e ∈ E, e.1 ∈ pieces (l e.1) (l e.2) ∧ e.2 ∈ pieces (l e.2) (l e.1) ∧ z e.1 = z e.2)
    (hp : ∀ x y, profNorm (pieces x y) z w ≤ K * side U V W x y) :
    cross E w w ≤ K^2 * (∑ x, value U V W x)^2 := by
  let f : T × T → (A × B × C) × (A × B × C) := Prod.map l l
  have hh (x y : A × B × C) :
      cross (fibre E f (x,y)) w w ≤ K^2 * (value U V W x * value U V W y) := by
    have ht : ∀ e ∈ fibre E f (x,y), e.1 ∈ pieces x y ∧ e.2 ∈ pieces y x ∧ z e.1 = z e.2 := by
      intro e h
      obtain ⟨hm,hh⟩ := mem_filter.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact he e hm
    refine (cross_bound (E := fibre E f (x,y)) z z w w
      (fun e h => (ht e h).1) (fun e h => (ht e h).2.1) (fun e h => (ht e h).2.2)).trans ?_
    refine (mul_le_mul (hp x y) (hp y x) (profNorm_nonneg _ _ _)
      ((profNorm_nonneg _ _ _).trans (hp x y))).trans_eq ?_
    unfold value side
    ring
  calc
    _ = ∑ t, cross (fibre E f t) w w := (sum_fiberwise E f _).symm
    _ ≤ ∑ t : (A × B × C) × (A × B × C), K^2 * (value U V W t.1 * value U V W t.2) :=
      sum_le_sum fun t _ => hh _ _
    _ = _ := by rw [← mul_sum,Fintype.sum_prod_type,sq (∑ x, value U V W x),sum_mul]; simp [mul_sum]

theorem two_triangles {E : Finset (T × T)} {z : T → D} {w : T → ℂ}
    {l : T → A × B × C} {pieces : (A × B × C) → (A × B × C) → Finset T}
    {K : ℝ} {I J L : Finset ℤ} {f : ℤ → A × B} {g : ℤ → A × C} {h : ℤ → B × C}
    {u v b : ℤ → ℂ}
    (he : ∀ e ∈ E, e.1 ∈ pieces (l e.1) (l e.2) ∧ e.2 ∈ pieces (l e.2) (l e.1) ∧ z e.1 = z e.2)
    (hp : ∀ x y, profNorm (pieces x y) z w ≤ K *
      side (block I f u) (block J g v) (block L h b) x y) :
    cross E w w ≤ K^2 * (mass I u * mass J v * mass L b) := by
  refine (join he hp).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hu := trace (block I f u) (block J g v) (block L h b) (fun _ => twoNorm_nonneg _ _)
  rw [block_sq,block_sq,block_sq] at hu
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (twoNorm_nonneg _ _) (twoNorm_nonneg _ _)) (twoNorm_nonneg _ _))
    hu 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (mass_nonneg _ _),
    Real.sq_sqrt (mass_nonneg _ _),Real.sq_sqrt (mass_nonneg _ _)]

end BoxMoments.Cycles
