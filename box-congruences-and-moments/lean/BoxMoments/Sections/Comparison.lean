module

public import BoxMoments.Sections.Places

/-!
# Comparing two metrics and summing effective local heights

At exceptional places the logarithmic difference extends as the log
of a continuous positive ratio on a compact set. At all other places
the two frames agree. A change of rational generator is handled
separately by the product formula.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sections

open Metrics

variable {Ω : Type*}

structure Ratio (f : Ω → ℝ) where
  X : Type
  [topology : TopologicalSpace X]
  K : Set X
  compact : IsCompact K
  value : X → ℝ
  continuous : ContinuousOn value K
  positive : ∀ x ∈ K, 0 < value x
  extendsLog : ∀ y, ∃ x ∈ K, f y = Real.log (value x)

theorem Ratio.bounded {f : Ω → ℝ} (h : Ratio f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C := by
  let : TopologicalSpace h.X := h.topology
  obtain ⟨C,hC,hb⟩ := compact_log h.compact h.value h.continuous h.positive
  refine ⟨C,hC,fun y => ?_⟩
  obtain ⟨x,hx,he⟩ := h.extendsLog y
  rw [he]
  exact hb x hx

structure Comparison (f g : Ω → Frame) where
  archimedean : Ratio (fun x => (f x).1 - (g x).1)
  bad : Finset ℕ
  ratios : ∀ p ∈ bad, Ratio (fun x => (f x).2 p - (g x).2 p)
  good : ∀ p ∉ bad, ∀ x, (f x).2 p = (g x).2 p

variable {f g : Ω → Frame}

theorem Comparison.bounded (h : Comparison f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |total (f x) - total (g x)| ≤ C := by
  obtain ⟨A,hA,ha⟩ := h.archimedean.bounded
  have hl (p : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |(f x).2 p - (g x).2 p| ≤ B := by
    by_cases hp : p ∈ h.bad
    · exact (h.ratios p hp).bounded
    exact ⟨0,le_rfl,fun x => by rw [h.good p hp x,sub_self,abs_zero]⟩
  choose B hB hb using hl
  refine ⟨A+∑ p ∈ h.bad, B p,add_nonneg hA (sum_nonneg (fun p _ => hB p)),fun x => ?_⟩
  have hs : (f x-g x).2.support ⊆ h.bad := by
    intro p hp
    by_contra hn
    rw [Finsupp.mem_support_iff,Prod.snd_sub,sub_apply,h.good p hn x,sub_self] at hp
    exact hp rfl
  rw [← map_sub,total_formula _ _ hs]
  exact (abs_add_le _ _).trans (add_le_add (ha x)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _ => hb p x))))

variable {s : ℕ → Ω → ℝ}

def ofEffective (M : Effective s) (x : Ω) : Frame :=
  (-Real.log (M.infinity x),Finsupp.onFinset (M.support x) (fun p => -Real.log (s p x))
    (by
      intro p hp
      by_contra hn
      exact hp (by rw [M.one x p hn,Real.log_one,neg_zero])))

theorem total_effective (M : Effective s) (x : Ω) :
    total (ofEffective M x) = M.height x := by
  have hs : (ofEffective M x).2.support ⊆ M.support x := by
    simp only [ofEffective]
    exact Finsupp.support_onFinset_subset
  rw [total_formula _ _ hs]
  simp only [ofEffective,Finsupp.onFinset_apply,Effective.height]

theorem lower_effective (M : Effective s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, -C ≤ total (ofEffective M x) := by
  obtain ⟨C,hC,h⟩ := M.partial_height
  refine ⟨C,hC,fun x => ?_⟩
  rw [total_effective]
  have hh := h x ∅
  rw [sum_empty] at hh
  linarith

end BoxMoments.Sections
