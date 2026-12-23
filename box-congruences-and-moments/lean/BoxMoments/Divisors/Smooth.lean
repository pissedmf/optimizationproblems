module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# A tangent direction at a transcendental residue

Lift the identity to dual numbers using the chosen transcendental element as
a coordinate. We use the same formal smoothness for coefficient sections
of truncated discrete valuation rings.
-/

@[expose] public section

noncomputable section

open Polynomial TrivSqZeroExt
open scoped nonZeroDivisors

namespace BoxMoments.Divisors

theorem smooth_field (k K : Type*) [Field k] [Field K] [CharZero k] [Algebra k K] :
    Algebra.FormallySmooth k K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis k K
  have := h.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

theorem smooth_over_domain (A K : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Field K] [Algebra A K] (hi : Function.Injective (algebraMap A K)) :
    Algebra.FormallySmooth A K := by
  let L := FractionRing A
  let g : L →+* K := IsFractionRing.lift hi
  let := g.toAlgebra
  have : IsScalarTower A L K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have : Algebra.FormallySmooth A L :=
    Algebra.FormallySmooth.of_isLocalization A⁰
  have := smooth_field L K
  exact Algebra.FormallySmooth.comp A L K

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
theorem dual_square (π : DualNumber k →+* k) (he : ∀ v, π v = v.fst) :
    IsNilpotent (RingHom.ker π) := by
  refine ⟨2,?_⟩
  change RingHom.ker π ^ 2 = (⊥ : Ideal (DualNumber k))
  erw [pow_two (RingHom.ker π)]
  apply le_bot_iff.mp
  refine Ideal.mul_le.mpr ?_
  intro x hx y hy
  rw [RingHom.mem_ker,he] at hx hy
  change x*y = 0
  ext <;> simp [hx,hy]

omit [CharZero k] in
def tangent (f : k →+* DualNumber k) (hf : ∀ z, (f z).fst = z) :
    Derivation ℤ k k where
  toLinearMap := AddMonoidHom.toIntLinearMap
    { toFun := fun z => (f z).snd
      map_zero' := by simp
      map_add' := by simp }
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' a b := by
    change (f (a*b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul,DualNumber.snd_mul,hf,hf]
    ring

omit [CharZero k] in
theorem tangent_direction [Algebra ℚ k] {x : k} (hx : Transcendental ℚ x) :
    ∃ D : Derivation ℤ k k, D x = 1 := by
  let g : ℚ[X] →ₐ[ℚ] k := aeval x
  let f : ℚ[X] →ₐ[ℚ] DualNumber k := aeval (inl x + DualNumber.eps)
  let p := fstHom ℚ k k
  have hp : p.comp f = g := by ext; simp [f,g,p]
  let := g.toRingHom.toAlgebra
  let := f.toRingHom.toAlgebra
  have := smooth_over_domain ℚ[X] k (transcendental_iff_injective.mp hx)
  let π : DualNumber k →ₐ[ℚ[X]] k :=
    { p.toRingHom with commutes' := fun r => DFunLike.congr_fun hp r }
  have hsur : Function.Surjective π := fun z => ⟨inl z,rfl⟩
  have hnil := dual_square π.toRingHom (fun _ => rfl)
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℚ[X] k) π hsur hnil
  have he (z : k) : (h z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℚ[X] k) π hsur hnil z
  refine ⟨tangent h.toRingHom he,?_⟩
  have hm : h (g X) = f X := h.commutes X
  simp only [g,f,aeval_X] at hm
  change (h x).snd = 1
  simp [hm]

end BoxMoments.Divisors
