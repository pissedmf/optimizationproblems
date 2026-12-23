module

public import BoxMoments.Poles.Germ

/-!
# Retaining all polynomial relations under specialization

A point with coordinates in a valuation ring is reduced, then the
finitely generated algebra of residue coordinates is specialized to
the algebraically closed ground field. The relations need not be
given in advance as a finite list.
-/

@[expose] public section

noncomputable section

open MvPolynomial IsLocalRing

namespace BoxMoments.Poles

variable {k K σ : Type*} [Field k] [Field K]

theorem descend [Finite σ] [IsAlgClosed k] (φ : k →+* K) (x : σ → K) :
    ∃ y : σ → k, ∀ P : MvPolynomial σ k, eval₂Hom φ x P = 0 → eval y P = 0 := by
  let := φ.toAlgebra
  let A := Algebra.adjoin k (Set.range x)
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range x)
  obtain ⟨f⟩ := Curves.point (K := k) k A
  let a (i : σ) : A := ⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨f ∘ a,fun P hP => ?_⟩
  have he : eval₂Hom (algebraMap k A) a P = 0 := by
    apply Subtype.val_injective
    change A.val.toRingHom _ = A.val.toRingHom 0
    rw [map_eval₂Hom,map_zero]
    exact hP
  have hf := congrArg f.toRingHom he
  rw [map_eval₂Hom,map_zero,show f.toRingHom.comp (algebraMap k A) =
    RingHom.id k from RingHom.ext fun t => f.commutes t] at hf
  exact hf

theorem specialize [Finite σ] [IsAlgClosed k] (V : ValuationSubring K) (φ : k →+* V)
    (v : σ → V) :
    ∃ y : σ → k, (∀ i, v i = 1 → y i = 1) ∧ (∀ i, residue V (v i) = 0 → y i = 0) ∧
      ∀ P : MvPolynomial σ k, eval₂Hom (V.subtype.comp φ) (V.subtype ∘ v) P = 0 →
        eval y P = 0 := by
  obtain ⟨y,hy⟩ := descend ((residue V).comp φ) (residue V ∘ v)
  refine ⟨y,fun i hi => ?_,fun i hi => ?_,fun P hP => ?_⟩
  · have he := hy (X i - 1) (by simp [hi])
    simpa [sub_eq_zero] using he
  · simpa using hy (X i) (by simp [hi])
  apply hy
  have he : eval₂Hom φ v P = 0 := by
    apply Subtype.val_injective
    change V.subtype _ = V.subtype 0
    rw [map_eval₂Hom,map_zero]
    exact hP
  exact (map_eval₂Hom φ v (residue V) P).symm.trans (by rw [he,map_zero])

theorem evaluate (x : ℕ → σ → k) (P : MvPolynomial σ k) (hP : ∀ n, eval (x n) P = 0) :
    eval₂Hom inc (fun i => germ fun n => x n i) P = 0 := by
  rw [inc,← map_eval₂Hom (Pi.constRingHom ℕ k) (fun i n => x n i) germ]
  have hh : eval₂Hom (Pi.constRingHom ℕ k) (fun i n => x n i) P = 0 := by
    funext n
    change Pi.evalRingHom _ n (eval₂Hom (Pi.constRingHom ℕ k) (fun i n => x n i) P) = 0
    rw [map_eval₂Hom]
    exact hP n
  rw [hh,map_zero]

end BoxMoments.Poles
