module

public import BoxMoments.Divisors.Components
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Uniform denominators in a family of rational evaluations

The prime can vary with the evaluation. Only the finitely many coefficients
in the monic equations must have a common clearing factor.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Divisors

variable {p n : ℕ} [Fact p.Prime] {x y : ℚ}

theorem norm_power (p : ℕ) [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicNorm p (x^n) = padicNorm p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,padicNorm.mul,ih]

theorem norm_product (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x*y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hy).trans hx

theorem bounded_root {a : ℕ → ℚ} (h : Equation x y n a) (hy : y ≠ 0)
    (hn : 0 < n) {D : ℕ} (ha : ∀ i < n, padicNorm p (D * a i) ≤ 1) :
    padicNorm p (D * (x/y)) ≤ 1 := by
  let w : ℚ := D * (x/y)
  have he : w^n = ∑ i ∈ range n, ((D:ℚ)^(n-i) * a i) * w^i := by
    unfold w
    rw [mul_pow,h.ratio hy,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have he : (D:ℚ)^n = (D:ℚ)^(n-i) * (D:ℚ)^i := by
      rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]
    rw [he,mul_pow]; ring
  by_contra! hw
  have hh (i : ℕ) (hi : i ∈ range n) : padicNorm p (((D:ℚ)^(n-i) * a i) * w^i) <
      padicNorm p w ^ n := by
    have hi' := mem_range.mp hi
    rw [padicNorm.mul,norm_power]
    refine (mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg _) _) ?_).trans_lt
      (pow_lt_pow_right₀ hw hi')
    rw [show n-i = (n-i-1)+1 by omega,pow_succ,mul_assoc]
    apply norm_product _ (ha _ hi')
    rw [norm_power]
    exact pow_le_one₀ (padicNorm.nonneg _) (padicNorm.of_nat D)
  have hl := padicNorm.sum_lt (show (range n).Nonempty from ⟨0,mem_range.mpr hn⟩) hh
  rw [← he,norm_power] at hl
  exact (lt_irrefl _ hl)

variable {α : Type*} {p₀ : α → ℕ} {z w : α → ℚ}

def Small (p₀ : α → ℕ) (z : α → ℚ) := ∀ a, padicNorm (p₀ a) (z a) ≤ 1

def Bounded (p₀ : α → ℕ) (z : α → ℚ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ a, padicNorm (p₀ a) (D * z a) ≤ 1

theorem Small.bounded (h : Small p₀ z) : Bounded p₀ z :=
  ⟨1,Nat.one_pos,fun a => by simpa using h a⟩

theorem Bounded.const (hp : ∀ a, (p₀ a).Prime) (x : ℚ) :
    Bounded p₀ (algebraMap ℚ (α → ℚ) x) := by
  refine ⟨x.den,x.den_pos,fun a => ?_⟩
  have : Fact (p₀ a).Prime := ⟨hp a⟩
  change padicNorm (p₀ a) (x.den * x) ≤ 1
  have he := (div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x)
  rw [mul_comm,← he]
  exact padicNorm.of_int _

theorem Bounded.add (hp : ∀ a, (p₀ a).Prime) (hz : Bounded p₀ z) (hw : Bounded p₀ w) :
    Bounded p₀ (z+w) := by
  obtain ⟨A,hA,ha⟩ := hz
  obtain ⟨B,hB,hb⟩ := hw
  refine ⟨A*B,mul_pos hA hB,fun a => ?_⟩
  have : Fact (p₀ a).Prime := ⟨hp a⟩
  rw [Pi.add_apply,Nat.cast_mul,mul_add,mul_comm (A:ℚ),mul_assoc,
    mul_comm (B:ℚ) (A:ℚ),mul_assoc]
  exact padicNorm.nonarchimedean.trans (max_le
    (norm_product (padicNorm.of_nat _) (ha a)) (norm_product (padicNorm.of_nat _) (hb a)))

theorem Bounded.mul (hp : ∀ a, (p₀ a).Prime) (hz : Bounded p₀ z) (hw : Bounded p₀ w) :
    Bounded p₀ (z*w) := by
  obtain ⟨A,hA,ha⟩ := hz
  obtain ⟨B,hB,hb⟩ := hw
  refine ⟨A*B,mul_pos hA hB,fun a => ?_⟩
  have : Fact (p₀ a).Prime := ⟨hp a⟩
  rw [Pi.mul_apply,Nat.cast_mul,mul_mul_mul_comm]
  exact norm_product (ha a) (hb a)

theorem bounded_adjoin (hp : ∀ a, (p₀ a).Prime) {s : Set (α → ℚ)}
    (hs : ∀ f ∈ s, Small p₀ f) (hz : z ∈ Algebra.adjoin ℚ s) : Bounded p₀ z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact (hs x hx).bounded
  | algebraMap r => exact Bounded.const hp r
  | add _ _ _ _ hx hy => exact Bounded.add hp hx hy
  | mul _ _ _ _ hx hy => exact Bounded.mul hp hx hy

end BoxMoments.Divisors
