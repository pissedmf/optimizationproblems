module

public import BoxMoments.Families.Normal
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# A dense smooth affine chart on the generic support

The local ring at the generic point is the fraction field. In
characteristic zero that extension is formally smooth. Openness produces
a single nonzero element, which can then be cleared to integral germs.
-/

@[expose] public section

noncomputable section

open Algebra MvPolynomial

namespace BoxMoments.Families

open Asymptotic Geometry

section Algebra

variable (K B : Type*) [Field K] [CharZero K] [CommRing B] [IsDomain B]
  [Algebra K B] [FiniteType K B]

theorem smooth_generic : IsSmoothAt K (⊥ : Ideal B) := by
  let L := Localization.AtPrime (⊥ : Ideal B)
  have : IsFractionRing B L := by
    change IsLocalization (nonZeroDivisors B) L
    rw [← Ideal.primeCompl_bot]
    exact Localization.isLocalization
  let : Field L := IsFractionRing.toField B
  have : EssFiniteType B L := .of_isLocalization _ (⊥ : Ideal B).primeCompl
  have : EssFiniteType K L := .comp _ B _
  exact FormallySmooth.of_perfectField (L := L)

theorem exists_smooth : ∃ a : B, a ≠ 0 ∧
    ↑(PrimeSpectrum.basicOpen a) ⊆ smoothLocus K B := by
  have : FinitePresentation K B := FinitePresentation.of_finiteType.mp inferInstance
  have := smooth_generic K B
  obtain ⟨a,ha,h⟩ := IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal B)
  exact ⟨a,ha,basicOpen_subset_smoothLocus_iff_smooth.mpr h⟩

end Algebra

variable {S : Scale} {ι : Type*} [Finite ι] (V : Fibre S ι)

theorem dimension : ∃ d : ℕ, ringKrullDim (FibreRing V) = d ∧ 1 ≤ d := by
  have : V.ideal.IsPrime := V.prime
  have h : ringKrullDim (FibreRing V) ≤ (Nat.card ι : WithBot ℕ∞) := by
    refine (ringKrullDim_quotient_le V.ideal).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add,
      ENat.card_eq_coe_natCard,WithBot.coe_natCast]
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((show (⊥ : WithBot ℕ∞) < 0 from WithBot.bot_lt_coe _).trans_le
      (ringKrullDim_nonneg_of_nontrivial (R := FibreRing V))))
  rw [← hm,← WithBot.coe_natCast,WithBot.coe_le_coe] at h
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp
    (ne_of_lt (h.trans_lt (ENat.natCast_lt_top _)))
  have he : ringKrullDim (FibreRing V) = d := by rw [← hm,← hd,WithBot.coe_natCast]
  exact ⟨d,he,positive V he⟩

end BoxMoments.Families
