module

public import BoxMoments.Surface.Horizontal
public import BoxMoments.Surface.Transform
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Identifying the numerical divisor space

The numerical input is generation by primes and numerical triviality
of principal divisors. Use the equation of each horizontal prime to
express its class on the boundary. Pushforward and exceptional fibres
then prove that the eleven strict boundary classes are a basis.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Tower E F}

structure Classes (B : Tower E F) where
  horizontal : Horizontal → F
  generate : Submodule.span ℝ (Set.range B.prime ∪ Set.range horizontal) = ⊤
  principal : ∀ f : Affine, f ≠ 0 →
    (∑ᶠ Q, (Horizontal.mult f Q:ℝ) • horizontal Q) +
      (∑ A, (order f A:ℝ) • B.prime A) = 0

namespace Classes

variable (G : Classes B)

def primes := Set.range B.prime ∪ Set.range G.horizontal

theorem horizontal_eq (Q : Horizontal) :
    G.horizontal Q = B.strict (poles (lift Q.equation)) := by
  have h := G.principal _ Q.prime.ne_zero
  rw [Q.isolate] at h
  rw [B.decompose]
  simp only [ord_eq,neg_smul,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at h
  exact h

theorem generated : G.primes ⊆ Set.range B.strict := by
  rintro _ (⟨A,rfl⟩ | ⟨Q,rfl⟩)
  · exact ⟨Pi.single A 1,rfl⟩
  exact ⟨_,(G.horizontal_eq Q).symm⟩

include G in
theorem surjective : Function.Surjective B.strict := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← G.generate]
  exact Submodule.span_le.mpr G.generated

def equivalence : Coordinates ≃L[ℝ] F :=
  (LinearEquiv.ofBijective B.strict ⟨B.injective,G.surjective⟩).toContinuousLinearEquiv

theorem apply (v) : G.equivalence v = B.strict v := rfl

theorem coordinates (v) : G.equivalence.symm (B.strict v) = v :=
  G.equivalence.symm_apply_apply v

include G in
theorem dimension : Module.finrank ℝ F = 11 := by
  rw [← G.equivalence.toLinearEquiv.finrank_eq]
  exact (Module.finrank_pi ℝ).trans counts.2.2

end Classes

end BoxMoments.Surface.Boundary
