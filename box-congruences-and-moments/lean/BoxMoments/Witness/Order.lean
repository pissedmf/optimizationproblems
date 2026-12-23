module

public import BoxMoments.Witness.Generators

/-!
# Order bounds for the chart identities

We only need the lower filtration of an additive order. Keeping this
part of the structure separate lets the same arguments work over the
coefficient field and over its formal power series.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Witness

structure Orders (R : Type*) [CommRing R] where
  high : R → ℝ → Prop
  zero : ∀ t, high 0 t
  integer : ∀ z : ℤ, high z 0
  lower : ∀ {x s t}, high x t → s ≤ t → high x s
  add : ∀ {x y t}, high x t → high y t → high (x+y) t
  mul : ∀ {x y s t}, high x s → high y t → high (x*y) (s+t)

namespace Orders

variable {R : Type*} [CommRing R] (D : Orders R) {x y : R} {s t : ℝ}

theorem one : D.high 1 0 := by simpa using D.integer 1

theorem neg (h : D.high x t) : D.high (-x) t := by
  simpa using D.mul (D.integer (-1)) h

theorem sub (h : D.high x t) (g : D.high y t) : D.high (x-y) t := by
  rw [sub_eq_add_neg]
  exact D.add h (D.neg g)

theorem sum {J : Type*} {f : J → R} {I : Finset J} (h : ∀ i ∈ I, D.high (f i) t) :
    D.high (∑ i ∈ I, f i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact D.zero _
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact D.add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {J : Type*} {f : J → R} {I : Finset J} {b : J → ℝ}
    (h : ∀ i ∈ I, D.high (f i) (b i)) : D.high (∏ i ∈ I, f i) (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact D.one
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact D.mul (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem pow (n : ℕ) (h : D.high x s) : D.high (x^n) (n*s) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact D.one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact D.mul ih h

end Orders

variable {A J : Type*} [CommRing A]

theorem polynomial_cost (f : MvPolynomial J A)
    (test : ∀ (R : Type) [CommRing R], Orders R → (MvPolynomial J A →+* R) → ℝ → Prop)
    (hc : ∀ a : A, ∃ n : ℕ, ∀ (R : Type) [CommRing R] (D : Orders R)
      (ψ : MvPolynomial J A →+* R) (b : ℝ), 0 ≤ b → test R D ψ b →
        D.high (ψ (MvPolynomial.C a)) (-(n : ℝ)*b))
    (hx : ∀ j : J, ∀ (R : Type) [CommRing R] (D : Orders R)
      (ψ : MvPolynomial J A →+* R) (b : ℝ), 0 ≤ b → test R D ψ b →
        D.high (ψ (MvPolynomial.X j)) (-b)) :
    ∃ n : ℕ, ∀ (R : Type) [CommRing R] (D : Orders R)
      (ψ : MvPolynomial J A →+* R) (b : ℝ), 0 ≤ b → test R D ψ b →
        D.high (ψ f) (-(n : ℝ)*b) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact hc a
  | add f g hf hg =>
    obtain ⟨n,hn⟩ := hf
    obtain ⟨m,hm⟩ := hg
    refine ⟨n+m,fun R _ D ψ b hb ht => ?_⟩
    rw [map_add,Nat.cast_add]
    exact D.add (D.lower (hn R D ψ b hb ht) (by nlinarith [Nat.cast_nonneg (α := ℝ) m]))
      (D.lower (hm R D ψ b hb ht) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  | mul_X f j hf =>
    obtain ⟨n,hn⟩ := hf
    refine ⟨n+1,fun R _ D ψ b hb ht => ?_⟩
    rw [map_mul,Nat.cast_add,Nat.cast_one]
    exact D.lower (D.mul (hn R D ψ b hb ht) (hx j R D ψ b hb ht)) (by linarith)

end BoxMoments.Witness
