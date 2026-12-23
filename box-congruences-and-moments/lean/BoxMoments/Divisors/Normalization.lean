module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Normalization of a finite type domain over the rationals

Apply Noether normalization and use finiteness of the integral closure
of the polynomial ring in the resulting finite separable field extension.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Divisors

abbrev Normal (R : Type*) [CommRing R] := integralClosure R (FractionRing R)

variable (R : Type*) [CommRing R] [IsDomain R]

theorem normal_closed : IsIntegrallyClosed (Normal R) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem normalization_over (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A R] [Module.Finite A R]
    [Module.IsTorsionFree A R] : IsNoetherianRing (Normal R) := by
  have : IsIntegralClosure (Normal R) A (FractionRing R) := by
    refine ⟨IsIntegralClosure.algebraMap_injective _ R _,fun {x} => ?_⟩
    exact ⟨fun h => ⟨⟨x,h.tower_top⟩,rfl⟩,by
      rintro ⟨y,rfl⟩
      exact isIntegral_trans (A := R) _ y.property⟩
  exact IsIntegralClosure.isNoetherianRing A (FractionRing A) (FractionRing R) (Normal R)

theorem normal_noetherian [Algebra ℚ R] [Algebra.FiniteType ℚ R] :
    IsNoetherianRing (Normal R) := by
  obtain ⟨n,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℚ R
  let A := MvPolynomial (Fin n) ℚ
  let := g.toRingHom.toAlgebra
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have : Module.Finite A R := RingHom.finite_algebraMap.mp hf
  exact normalization_over R A

omit [IsDomain R] in
theorem into_normal : Function.Injective (algebraMap R (Normal R)) := by
  intro x y he
  have hh := congrArg (algebraMap (Normal R) (FractionRing R)) he
  exact IsFractionRing.injective R (FractionRing R) hh

end BoxMoments.Divisors
