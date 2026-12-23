module

public import BoxMoments.Factors.Boundary
public import BoxMoments.Factors.Specialize

/-!
# Lemma 2.1 for an exact identity

Only linear independence of each block and the field structure are
needed. A single nonzero projection of each original value suffices,
so no divisor theory on a finite extension is required.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Factors.Family

open Poles

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] (D : Family k F ι)
    [Fintype ι] [DecidableEq ι] [IsAlgClosed k]

omit [DecidableEq ι] [IsAlgClosed k] in
theorem initial_ne (ha : (∏ i, D.term D.initial i) = D.c) (i : ι) :
    D.term D.initial i ≠ 0 := by
  have ht : (∏ i, D.term D.initial i) ≠ 0 := by rw [ha]; exact D.nonzero
  exact prod_ne_zero_iff.mp ht _ (mem_univ i)

theorem exact_product (ha : (∏ i, D.term D.initial i) = D.c) :
    D.dimension ⊥ ≤ Fintype.card ι := by
  have he (i : ι) : ∃ f : F →ₗ[k] k, f (D.term D.initial i) ≠ 0 := by
    obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show D.term D.initial i ∉ (⊥ : Submodule k F) from D.initial_ne ha i) inferInstance
    exact ⟨f,hf⟩
  choose f hf using he
  let g : Unit → ι → F →ₗ[k] k := fun _ => f
  have ha' : D.initial ∈ D.solutions ⊥ := by simp [solutions,ha]
  suffices (D.fixed ⊥ g).Finite by simpa using D.cut_bound ⊥ g ha' this
  by_contra hinf
  obtain ⟨y,hy⟩ := Poles.limit hinf
  have hb := D.boundary hy
  rw [Submodule.mem_bot] at hb
  refine mul_ne_zero ?_ ?_ hb
  · exact prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (D.leading_ne hy i hi)
  · refine prod_ne_zero_iff.mpr fun i hi h0 => hf i ?_
    change g () i (D.term D.initial i) = 0
    rw [← D.retain hy () i (mem_compl.mp hi),h0,map_zero]

end BoxMoments.Factors.Family
