module

public import BoxMoments.Poles.Problem

/-!
# The residual contact after removing the leading factors

Each escaping block determines a nonzero leading function. We subtract
its zero divisor with pole allowance, multiplied by its individual
degree. The estimate also covers a zero residual evaluation.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles.Problem

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (D : Problem k F α d)

def cost (y : Slots D.n → k) (i : ι) (p : Fin D.s) :=
  D.C.charge (D.B i) (value D.b (num y) i) (D.q p)

def product (y : Slots D.n → k) :=
  ∏ i ∈ escaping y, value D.b (num y) i ^ d i

variable {D} {y : Slots D.n → k} {S : Set (Vector D.n k)}

omit [Fintype ι] [DecidableEq ι] in
theorem nonzero (h : Limit S y) {i} (hi : den y i = 0) :
    value D.b (num y) i ≠ 0 := D.independent _ i (h.nonzero hi)

theorem budget (h : Limit S y) : ∀ i ∈ escaping y, ∑ p, D.cost y i p ≤ D.data.h i :=
  fun i hi => Curve.contacts (D.bounded _ i) (nonzero h (mem_escaping.mp hi)) D.q

omit [DecidableEq ι] in
theorem product_ne (h : Limit S y) : D.product y ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hi => pow_ne_zero _ (nonzero h (mem_escaping.mp hi))

theorem loss (h : Limit S y) (p : Fin D.s) :
    (D.C.place (D.q p)).ord (D.product y) ≤
      (D.data.loss d (escaping y) (D.cost y) p : ℤ) := by
  let P := D.C.place (D.q p)
  have hn (i) (hi : i ∈ escaping y) : value D.b (num y) i ≠ 0 :=
    nonzero h (mem_escaping.mp hi)
  rw [product,P.prod (escaping y) (fun i => value D.b (num y) i ^ d i)
    (fun i hi => pow_ne_zero _ (hn i hi))]
  unfold Geometry.Contacts.loss
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  rw [P.pow (hn i hi),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (D.C.charge_ge _ _ _) (Nat.cast_nonneg _)

def reset (D : Problem k F α d) (J : Finset ι) (y : Slots D.n → k) : Vector D.n k :=
  fun i => if i ∈ J ∪ escaping y then D.initial i else affine y i

theorem reset_eq (J : Finset ι) :
    D.eval (J ∪ escaping y) (D.reset J y) = D.eval (J ∪ escaping y) (affine y) := by
  rw [eval,eval,Grid.top,Grid.top]
  refine sum_congr rfl fun e _ => congrArg (D.c e * ·) (prod_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ J ∪ escaping y <;> simp [Grid.factor,value,reset,hi]

theorem retain (h : Limit S y) {J : Finset ι} {w : ℕ → Vector D.n k} {b : ℕ}
    (ha : ∀ x ∈ S, agrees D.initial w b x) : agrees D.initial w b (D.reset J y) := by
  intro t ht i
  by_cases hi : i ∈ J ∪ escaping y
  · simp [reset,hi]
  simp only [reset,ite_eq_right hi]
  exact h.retain i _ _ (fun x hx => ha x hx t ht i)
    (fun he => hi (mem_union_right _ (mem_escaping.mpr he)))

theorem residual (h : Limit S y) {J : Finset ι} {f : Fin D.s → ℕ}
    (hd : Disjoint J (escaping y)) (hc : ∀ x ∈ S, D.contact J f x) :
    D.contact (J ∪ escaping y) (D.data.residual d f (escaping y) (D.cost y)) (D.reset J y) := by
  intro p
  rw [reset_eq]
  exact Place.residual _ (product_ne h) (loss h p)
    (h.boundary D.b d D.c J hd _ fun x hx => hc x hx p)

end BoxMoments.Poles.Problem
