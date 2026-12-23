module

public import BoxMoments.Dimension.Finite
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Dimension at a point from a finite cut

Local dimension is the height of the point ideal in the affine
coordinate ring. A list of equations cutting out a finite set makes
every point in the cut minimal over the ideal they generate.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Dimension

variable {k σ J : Type*} [Field k]

def atIdeal (I : Ideal (MvPolynomial σ k)) (x : σ → k) :=
  Ideal.map (Ideal.Quotient.mk I) (vanishingIdeal k {x})

variable [IsAlgClosed k] [Finite σ]

theorem at_prime {I : Ideal (MvPolynomial σ k)} {x : σ → k} (hx : x ∈ zeroLocus k I) :
    (atIdeal I x).IsPrime := by
  have := (point_maximal x).isPrime
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  intro P hp
  rw [mem_vanishingIdeal_iff]
  rintro _ rfl
  exact mem_zeroLocus_iff.mp hx P hp

theorem cut {I : Ideal (MvPolynomial σ k)} {x : σ → k} (hx : x ∈ zeroLocus k I)
    [Fintype J] (g : J → MvPolynomial σ k) (hg : ∀ j, eval x (g j) = 0)
    (hs : {z ∈ zeroLocus k I | ∀ j, eval z (g j) = 0}.Finite) :
    (atIdeal I x).height ≤ Fintype.card J := by
  classical
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let S := univ.image (f ∘ g)
  have hp := at_prime hx
  apply le_trans (b := (S.card:ℕ∞))
  swap
  · exact Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  refine ⟨⟨hp,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    apply Ideal.mem_map_of_mem
    rw [mem_vanishingIdeal_iff]
    rintro _ rfl
    rw [aeval_eq_eval]
    exact hg j
  intro Q hQ hle
  let P := Ideal.comap f Q
  have hpr : P.IsPrime := hQ.1.comap f
  have hI : I ≤ P := by
    intro t ht
    change f t ∈ Q
    rw [show f t = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ht]
    exact Q.zero_mem
  have hfin : (zeroLocus k P).Finite := by
    apply hs.subset
    intro z hz
    refine ⟨zeroLocus_anti_mono hI hz,fun j => ?_⟩
    rw [← aeval_eq_eval]
    apply mem_zeroLocus_iff.mp hz
    exact hQ.2 (Ideal.subset_span (show f (g j) ∈ S from mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  have he : P = Ideal.comap f (atIdeal I x) :=
    (maximal P hfin).eq_of_le (hp.comap f).ne_top (Ideal.comap_mono hle)
  exact (Ideal.comap_le_comap_iff_of_surjective f hf _ _).mp he.ge

end BoxMoments.Dimension
