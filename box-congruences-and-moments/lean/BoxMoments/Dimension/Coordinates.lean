module

public import BoxMoments.Dimension.Cut
public import BoxMoments.Poles.Functions

/-!
# Affine coordinates and closed linear conditions over an extension

A polynomial with function field coefficients may be required to take
values in a ground-field subspace. Scalar projections prove that the
condition persists throughout the affine closure of a set.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Dimension

open Poles

variable {k F σ : Type*} [Field k] [Field F] [Algebra k F]
    {S : Set (σ → k)} {x : σ → k}

def closure (S : Set (σ → k)) := zeroLocus k (vanishingIdeal k S)

def localDim (S : Set (σ → k)) (x : σ → k) := (atIdeal (vanishingIdeal k S) x).height

theorem holds (hx : x ∈ closure S) (P : MvPolynomial σ k) (h : ∀ t ∈ S, eval t P = 0) :
    eval x P = 0 := by
  rw [← aeval_eq_eval]
  exact mem_zeroLocus_iff.mp hx P (mem_vanishingIdeal_iff.mpr (fun t ht => by
    rw [aeval_eq_eval]
    exact h t ht))

theorem subspace (hx : x ∈ closure S) (P : MvPolynomial σ F) (L : Submodule k F)
    (h : ∀ t ∈ S, atPoint t P ∈ L) : atPoint x P ∈ L := by
  by_contra hn
  obtain ⟨g,hg,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨Q,hQ⟩ := project P g
  apply hg
  rw [← hQ]
  apply holds hx
  intro t ht
  rw [hQ,← Submodule.mem_bot k,← he]
  exact ⟨_,h t ht,rfl⟩

variable {ι : Type*} {n : ι → ℕ}

abbrev Variables (n : ι → ℕ) := Σ i, Fin (n i)

def pack (a : Vector n k) (j : Variables n) := a j.1 j.2

def unpack (x : Variables n → k) : Vector n k := fun i j => x ⟨i,j⟩

def polynomial (b : BasisData n F) (i : ι) : MvPolynomial (Variables n) F :=
  ∑ j, X ⟨i,j⟩ * C (b i j)

theorem read (b : BasisData n F) (x : Variables n → k) (i : ι) :
    atPoint x (polynomial b i) = value b (unpack x) i := by
  simp only [atPoint,polynomial,value,unpack,map_sum,map_mul,eval_X,Function.comp_apply,eval_C]

end BoxMoments.Dimension
