module

public import BoxMoments.LocalHeights.Diagonal

/-!
# Upper bounds from the common evaluation divisor

Every individual zero divisor contains the same divisor F. Its
coefficient in the main class varies between the two comparisons.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Sections

variable {Ω J : Type*} [Fintype J] {f : Ω → J → ℤ}

structure Minimum (f : Ω → J → ℤ) where
  metric : Ω → Frame
  divides : ∀ j, Below metric (fun z => zeroDivisor (f z j))

theorem Minimum.bound (D : Minimum f) (hn : ∀ z j, f z j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z j, Sections.total (D.metric z) ≤ hInt (f z j) + C := by
  have hh (j : J) : Bounded (Sections.total ∘ D.metric) (fun z => hInt (f z j)) := by
    obtain ⟨A,hA,h⟩ := (D.divides j).upper
    refine ⟨A,hA,fun z => ?_⟩
    simpa only [Function.comp_apply,total_zero (hn z j)] using h z
  exact uniform (l := fun _ => Sections.total ∘ D.metric) (r := fun j z => hInt (f z j)) hh

theorem combination {a b c d : Ω → Frame} {k : ℝ}
    (H : Equivalent a (fun z => b z + (2:ℝ) • c z + k • d z)) :
    Bounded (fun z => Sections.total (a z))
      (fun z => Sections.total (b z) + 2 * Sections.total (c z) + k * Sections.total (d z)) := by
  simpa only [Bounded,Function.comp_apply,map_add,map_smul,smul_eq_mul] using H.upper

theorem remaining {a b c : J → Ω → Frame} {k : ℝ}
    (H : ∀ j, Equivalent (a j) (fun z => b j z - k • c j z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z j, Sections.total (a j z) ≤
      Sections.total (b j z) - k * Sections.total (c j z) + C := by
  simpa only [Function.comp_apply,map_sub,map_smul,smul_eq_mul] using
    (uniform (l := fun j => Sections.total ∘ a j)
      (r := fun j z => Sections.total (b j z - k • c j z)) fun j => (H j).upper)

end BoxMoments.LocalHeights
