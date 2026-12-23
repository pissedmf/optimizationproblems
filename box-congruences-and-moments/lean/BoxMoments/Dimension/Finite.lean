module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# A prime with a finite affine zero set is maximal

If no point ideal is contained in the prime, multiply one separating
polynomial for every point. The Nullstellensatz puts that product in
the prime, but none of the factors belongs to it.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Dimension

variable {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]

theorem point_maximal (x : σ → k) : (vanishingIdeal k {x}).IsMaximal :=
  isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x,rfl⟩

theorem maximal (P : Ideal (MvPolynomial σ k)) [hp : P.IsPrime]
    (h : (zeroLocus k P).Finite) : P.IsMaximal := by
  classical
  by_contra hn
  have hs (x : σ → k) : ∃ f : MvPolynomial σ k, eval x f = 0 ∧ f ∉ P := by
    have ht : ¬ vanishingIdeal k {x} ≤ P := fun he => hn
      ((point_maximal x).eq_of_le hp.ne_top he ▸ point_maximal x)
    obtain ⟨f,hf,hn⟩ := Set.not_subset.mp ht
    refine ⟨f,?_,hn⟩
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hf x rfl
  choose f hf hg using hs
  have he : ∏ x ∈ h.toFinset, f x ∈ P := by
    apply (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) P).le
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_eq_eval,map_prod]
    exact prod_eq_zero (h.mem_toFinset.mpr hx) (hf x)
  obtain ⟨x,_,hx⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hg x hx

end BoxMoments.Dimension
