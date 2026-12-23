module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Prime-power divisibility as a local metric bound

The p-adic absolute value is the one on rational numbers normalized
by |p| = 1/p. These statements include the zero value of a generator.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Metrics

def size (p : ℕ) (x : ℤ) : ℝ := padicNorm p (x : ℚ)

variable {p a : ℕ}

theorem power_norm (hp : p.Prime) (a : ℕ) : padicNorm p ((p:ℚ)^a) = (p:ℚ)⁻¹ ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  induction a with
  | zero => rw [pow_zero,padicNorm.one,pow_zero]
  | succ a ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.padicNorm_p hp.one_lt,pow_succ]

theorem size_le (hp : p.Prime) {x : ℤ} (h : (p^a:ℤ) ∣ x) : size p x ≤ ((p:ℝ)^a)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,rfl⟩ := h
  unfold size
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,padicNorm.mul,power_norm hp,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,inv_pow]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast padicNorm.of_int (p := p) y)

/-- A continuous positive function on a compact set has uniform
two-sided logarithmic bounds. The empty domain is allowed. -/
theorem compact_log {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (f : X → ℝ) (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |Real.log (f x)| ≤ B := by
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,hh⟩ := hc.exists_isMaxOn h (hf.log (fun x hx => (hp x hx).ne')).abs
    exact ⟨_,abs_nonneg _,fun _ hy => hh hy⟩
  exact ⟨0,le_rfl,fun x hx => (h ⟨x,hx⟩).elim⟩

end BoxMoments.Metrics
