module

public import BoxMoments.Surface.Numerical
public import BoxMoments.Sections.Cone

/-!
# The closed effective cone in the numerical space

In strict boundary coordinates the eleven boundary generators are
the coordinate vectors and each horizontal prime has nonnegative
coordinates. The inverse coordinate map is continuous, so passing to
the closure of the cone introduces no new inequalities.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary.Classes

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Tower E F} (G : Classes B)

theorem prime_nonneg {v} (h : v ∈ G.primes) : 0 ≤ G.equivalence.symm v := by
  rcases h with ⟨A,rfl⟩ | ⟨Q,rfl⟩
  · rw [Tower.prime,G.coordinates]
    intro i
    simp [Pi.single_apply]
    split <;> norm_num
  rw [G.horizontal_eq,G.coordinates]
  intro i
  exact Nat.cast_nonneg _

theorem contained :
    PointedCone.hull ℝ G.primes ≤
      (PointedCone.positive ℝ Coordinates).comap G.equivalence.symm.toLinearMap := by
  apply Submodule.span_le.mpr
  exact fun _ h => G.prime_nonneg h

theorem orthant (v : Coordinates) :
    B.strict v ∈ Sections.cone G.primes ↔ 0 ≤ v := by
  constructor
  · intro h
    have hs : IsClosed {x | 0 ≤ G.equivalence.symm x} :=
      isClosed_le continuous_const G.equivalence.symm.continuous
    have ht : 0 ≤ G.equivalence.symm (B.strict v) :=
      closure_minimal (show (PointedCone.hull ℝ G.primes : Set F) ⊆
        {x | 0 ≤ G.equivalence.symm x} from fun _ hx => G.contained hx) hs h
    rwa [G.coordinates] at ht
  intro hv
  apply subset_closure
  rw [B.decompose]
  apply Submodule.sum_mem
  intro i _
  exact (PointedCone.hull ℝ G.primes).smul_mem (hv i)
    (PointedCone.subset_hull (Or.inl ⟨i,rfl⟩))

theorem threshold (t : ℝ) :
    B.strict (divisor t) ∈ Sections.cone G.primes ↔ 3/4 ≤ t := by
  rw [G.orthant,← Boundary.cone,← closed_cone,Boundary.threshold]

end BoxMoments.Surface.Boundary.Classes
