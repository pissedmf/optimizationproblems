module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A square list of generators for integral coefficient rows

The lattice spanned by the rows has a basis with at most as many
vectors as coefficients. Pad its basis by zero columns. All linear
evaluations have the same common kernel on either generating set.
-/

@[expose] public section

noncomputable section

open Finset Module Submodule

namespace BoxMoments.Systems

variable {κ : Type*} [Fintype κ]

theorem square (s : Set (κ → ℤ)) :
    ∃ v : κ → κ → ℤ, span ℤ (Set.range v) = span ℤ s := by
  classical
  let A := span ℤ s
  obtain ⟨m,b⟩ := A.basisOfPid (Pi.basisFun ℤ κ)
  have hm : Fintype.card (Fin m) ≤ Fintype.card κ := by
    rw [← finrank_eq_card_basis b,← finrank_pi ℤ]
    exact A.finrank_le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hm
  let f : Fin m → κ → ℤ := fun j => (b j).val
  let v := Function.extend e f (fun _ => 0)
  refine ⟨v,le_antisymm (span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show v (e j) = f j from e.injective.extend_apply ..]
      exact (b j).property
    rw [show v i = 0 from Function.extend_apply' f (fun _ => 0) i h]
    exact A.zero_mem
  intro x hx
  have hh : (⟨x,hx⟩ : A) ∈ (span ℤ (Set.range v)).comap A.subtype := by
    have hle : span ℤ (Set.range b) ≤ (span ℤ (Set.range v)).comap A.subtype := by
      refine span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact subset_span ⟨e j,e.injective.extend_apply f (fun _ => 0) j⟩
    rw [b.span_eq] at hle
    exact hle mem_top
  exact hh

variable {R : Type*} [CommRing R]

def linear (z : κ → R) : (κ → ℤ) →ₗ[ℤ] R where
  toFun u := ∑ j, (u j : R) * z j
  map_add' u v := by simp [add_mul,sum_add_distrib]
  map_smul' a u := by simp [zsmul_eq_mul,mul_sum,mul_assoc]

theorem same {s t : Set (κ → ℤ)} (he : span ℤ s = span ℤ t) (z : κ → R)
    (h : ∀ u ∈ s, linear z u = 0) : ∀ v ∈ t, linear z v = 0 := by
  have hh : span ℤ s ≤ LinearMap.ker (linear z) := span_le.mpr fun u hu => h u hu
  rw [he] at hh
  exact fun _ ht => hh (subset_span ht)

end BoxMoments.Systems
