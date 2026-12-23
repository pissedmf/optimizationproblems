module

public import BoxMoments.Witness.Estimate
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficientwise order bounds and first differences

A product of factors of order at least s changes by order at least
δ plus the sum of the orders if each factor changes by an extra δ.
This applies to formal series as well as field elements.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Witness.Orders

variable {R : Type*} [CommRing R] (D : Orders R)
  {s t δ : ℝ} {x y u v : R}

def series : Orders (PowerSeries R) where
  high f b := ∀ k, D.high (PowerSeries.coeff k f) b
  zero t k := by rw [map_zero]; exact D.zero t
  integer z k := by
    rw [← map_intCast (PowerSeries.C : R →+* PowerSeries R),PowerSeries.coeff_C]
    split
    · exact D.integer z
    exact D.zero _
  lower h ht k := D.lower (h k) ht
  add h g k := by rw [map_add]; exact D.add (h k) (g k)
  mul h g k := by
    rw [PowerSeries.coeff_mul]
    exact D.sum fun _ _ => D.mul (h _) (g _)

theorem constant (h : D.high x s) : D.series.high (PowerSeries.C x) s := by
  intro k
  rw [PowerSeries.coeff_C]
  split
  · exact h
  exact D.zero _

structure Close (δ s : ℝ) (x y : R) : Prop where
  left : D.high x s
  right : D.high y s
  diff : D.high (x-y) (δ+s)

variable {D}

theorem Close.add (h : D.Close δ s x y) (g : D.Close δ s u v) :
    D.Close δ s (x+u) (y+v) := by
  refine ⟨D.add h.left g.left,D.add h.right g.right,?_⟩
  rw [add_sub_add_comm]
  exact D.add h.diff g.diff

theorem Close.mul (h : D.Close δ s x y) (g : D.Close δ t u v) :
    D.Close δ (s+t) (x*u) (y*v) := by
  refine ⟨D.mul h.left g.left,D.mul h.right g.right,?_⟩
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by ring]
  exact D.add (D.lower (D.mul h.diff g.left) (by linarith))
    (D.lower (D.mul h.right g.diff) (by linarith))

theorem Close.lower (h : D.Close δ s x y) (ht : t ≤ s) : D.Close δ t x y :=
  ⟨D.lower h.left ht,D.lower h.right ht,D.lower h.diff (by linarith)⟩

theorem Close.pow (h : D.Close δ s x y) (n : ℕ) :
    D.Close δ (n*s) (x^n) (y^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    exact ⟨D.one,D.one,by rw [sub_self]; exact D.zero _⟩
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem close_prod {J : Type*} {I : Finset J} {f g : J → R} {u : J → ℝ}
    (h : ∀ j ∈ I, D.Close δ (u j) (f j) (g j)) :
    D.Close δ (∑ j ∈ I, u j) (∏ j ∈ I, f j) (∏ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty,prod_empty]
    exact ⟨D.one,D.one,by rw [sub_self]; exact D.zero _⟩
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem close_sum {J : Type*} {I : Finset J} {f g : J → R}
    (h : ∀ j ∈ I, D.Close δ s (f j) (g j)) :
    D.Close δ s (∑ j ∈ I, f j) (∑ j ∈ I, g j) := by
  refine ⟨D.sum fun i hi => (h i hi).left,D.sum fun i hi => (h i hi).right,?_⟩
  rw [← sum_sub_distrib]
  exact D.sum fun i hi => (h i hi).diff

theorem Close.transfer (h : D.Close δ s x y) (hx : D.high x t) :
    D.high y (min t (δ+s)) := by
  have hh := D.sub (D.lower hx (min_le_left t (δ+s))) (D.lower h.diff (min_le_right t (δ+s)))
  rwa [sub_sub_cancel] at hh

end BoxMoments.Witness.Orders
