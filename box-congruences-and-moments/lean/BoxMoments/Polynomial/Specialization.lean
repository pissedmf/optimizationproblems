module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Specialization of polynomial implications

A consequence of a system of integral polynomial equations over the
algebraic closure of the rationals holds in every field of sufficiently
large characteristic. We obtain an integer multiplier by localizing
the coefficient ring in the radical membership certificate.
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped nonZeroDivisors

namespace BoxMoments.Specialization

variable {σ : Type*} {S : Set (MvPolynomial σ ℤ)} {v : MvPolynomial σ ℤ}

def subst {K : Type*} [CommRing K] (x : σ → K) := eval₂Hom (Int.castRingHom K) x

@[simp] theorem subst_C {K : Type*} [CommRing K] (x : σ → K) (c : ℤ) :
    subst x (C c) = (c : K) := eval₂Hom_C _ _ _

@[simp] theorem subst_X {K : Type*} [CommRing K] (x : σ → K) (i : σ) :
    subst x (X i) = x i := eval₂Hom_X' _ _ _

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem subst_rat (x : σ → AlgebraicClosure ℚ) (f : MvPolynomial σ ℤ) :
    aeval x (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) f) = subst x f := by
  rw [aeval_eq_eval₂Hom, MvPolynomial.algebraMap_def, eval₂Hom_map_hom,
    RingHom.ext_int ((algebraMap ℚ (AlgebraicClosure ℚ)).comp (algebraMap ℤ ℚ))
    (Int.castRingHom (AlgebraicClosure ℚ))]
  rfl

/-- An integral Nullstellensatz certificate with a nonzero scalar multiplier. -/
theorem certificate [Finite σ] (h : ∀ x : σ → AlgebraicClosure ℚ,
    (∀ f ∈ S, subst x f = 0) → subst x v = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ k : ℕ, C d * v^k ∈ Ideal.span S := by
  let ι := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  have hr : ι v ∈ (Ideal.map ι (Ideal.span S)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff,
      Ideal.map_span, zeroLocus_span]
    intro x hx
    rw [subst_rat]
    refine h x fun f hf => ?_
    rw [← subst_rat]
    exact hx _ (Set.mem_image_of_mem ι hf)
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr
  rw [← map_pow] at hk
  obtain ⟨z, hz, hmul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (ℤ⁰.map (C (σ := σ))) (MvPolynomial σ ℚ) (Ideal.span S) _).mp hk
  obtain ⟨d, hd, rfl⟩ := Submonoid.mem_map.mp hz
  exact ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, k, hmul⟩

/-- Above the finite exceptional range every common zero still annihilates v. -/
theorem transfer [Finite σ] (h : ∀ x : σ → AlgebraicClosure ℚ,
    (∀ f ∈ S, subst x f = 0) → subst x v = 0) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ (K : Type*) [Field K] [CharP K p],
      ∀ x : σ → K, (∀ f ∈ S, subst x f = 0) → subst x v = 0 := by
  obtain ⟨d, hd, k, hk⟩ := certificate h
  refine ⟨d.natAbs, ?_⟩
  intro p hp K fK hK x hx
  have hne : (d : K) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) he)
  have hle : Ideal.span S ≤ RingHom.ker (subst x) :=
    Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (hx f hf)
  have hz := RingHom.mem_ker.mp (hle hk)
  rw [map_mul, map_pow, subst_C] at hz
  exact of_not_not fun hn => (mul_ne_zero hne (pow_ne_zero _ hn)) hz

end BoxMoments.Specialization
