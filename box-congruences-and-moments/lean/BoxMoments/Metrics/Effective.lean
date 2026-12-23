module

public import BoxMoments.Metrics.Contact

/-!
# Summing the local lower bounds

A finite normalization of local frames outside a fixed set of places
ensures that dropping any set of contributions costs a bounded amount.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Metrics

variable {Ω ι : Type*}

structure Effective (s : ℕ → Ω → ℝ) where
  infinity : Ω → ℝ
  support : Ω → Finset ℕ
  one : ∀ z, ∀ p ∉ support z, s p z = 1
  bad : Finset ℕ
  upper : ∀ p ∉ bad, ∀ z, s p z ≤ 1
  other : ∀ p ∈ bad, ∃ C : ℝ, ∀ z, s p z ≤ C
  arch : ∃ C : ℝ, ∀ z, infinity z ≤ C
  positive : ∀ z, 0 < infinity z ∧ ∀ p, 0 < s p z

namespace Effective

variable {s : ℕ → Ω → ℝ} {h : ℕ → Ω → Prop} {f : Ω → ι → ℤ} (M : Effective s)

def height (z : Ω) := -Real.log (M.infinity z) + ∑ p ∈ M.support z, -Real.log (s p z)

theorem bound_real {u : Ω → ℝ} (hu : ∀ z, 0 < u z) (h : ∃ C : ℝ, ∀ z, u z ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, Real.log (u z) ≤ B := by
  obtain ⟨C,hC⟩ := h
  exact ⟨Real.log (max 1 C), Real.log_nonneg (le_max_left _ _),fun z =>
    Real.log_le_log (hu z) ((hC z).trans (le_max_right _ _))⟩

theorem bound_finite (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (p ∉ M.bad → B = 0) ∧ ∀ z, Real.log (s p z) ≤ B := by
  by_cases hp : p ∈ M.bad
  · obtain ⟨B,hB,ht⟩ := bound_real (fun z => (M.positive z).2 p) (M.other p hp)
    exact ⟨B,hB,fun hn => (hn hp).elim,ht⟩
  exact ⟨0,le_rfl,fun _ => rfl,fun z =>
    Real.log_nonpos ((M.positive z).2 p).le (M.upper p hp z)⟩

theorem partial_height :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (T : Finset ℕ), (∑ p ∈ T, -Real.log (s p z)) ≤ M.height z + C := by
  obtain ⟨B,hB,hinf⟩ := bound_real (fun z => (M.positive z).1) M.arch
  choose c hc h0 hs using M.bound_finite
  refine ⟨B+∑ p ∈ M.bad, c p,add_nonneg hB (sum_nonneg (fun p _ => hc p)),fun z T => ?_⟩
  let V := T ∪ M.support z ∪ M.bad
  have ht : T ⊆ V := subset_union_left.trans subset_union_left
  have hm : M.support z ⊆ V := subset_union_right.trans subset_union_left
  have hh : M.bad ⊆ V := subset_union_right
  have h₁ : ∑ p ∈ M.support z, -Real.log (s p z) = ∑ p ∈ V, -Real.log (s p z) :=
    sum_subset hm (fun p _ hp => by rw [M.one z p hp,Real.log_one,neg_zero])
  have h₂ := sum_subset hh (fun p _ hp => h0 p hp)
  have h₃ := sum_le_sum_of_subset_of_nonneg (f := fun p => -Real.log (s p z) + c p) ht
    (fun p _ _ => by linarith [hs p z])
  rw [sum_add_distrib,sum_add_distrib] at h₃
  unfold height
  rw [h₁,h₂]
  linarith [hinf z,sum_nonneg (s := T) fun p _ => hc p]

theorem lower (D : Frames s h f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (q : ℕ), 0 < q → (∀ p ∈ q.primeFactors, h p z) →
      (∀ i, (q : ℤ) ∣ f z i) → Real.log q ≤ M.height z + C := by
  obtain ⟨B,hB,h₁⟩ := M.partial_height
  obtain ⟨A,hA,h₂⟩ := D.contact
  refine ⟨B+A,add_nonneg hB hA,fun z q hq hp hd => ?_⟩
  rw [← add_assoc]
  exact (h₂ z q hq hp hd).trans (add_le_add_left (h₁ z _) _)

end Effective

end BoxMoments.Metrics
