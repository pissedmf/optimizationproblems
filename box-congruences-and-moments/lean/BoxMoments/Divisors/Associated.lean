module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule

/-!
# A finite divisibility test in a normal Noetherian domain

For a nonzero t it suffices to localize at the associated primes of R/(t).
At each of them, the determinant trick gives a generator of the localized
maximal ideal. Hence these localizations are discrete valuation rings.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace BoxMoments.Divisors

variable {R : Type*} [CommRing R] {t z : R} {P : Ideal R}

abbrev Support (t : R) := ↥(associatedPrimes R (R ⧸ Ideal.span {t}))

theorem finite_support [IsNoetherianRing R] (t : R) : Finite (Support t) :=
  (associatedPrimes.finite R (R ⧸ Ideal.span {t})).to_subtype

theorem support_prime (p : Support t) : p.val.IsPrime :=
  IsAssociatedPrime.isPrime p.property

theorem annihilates (t z a : R) :
    a ∈ (⊥ : Submodule R (R ⧸ Ideal.span {t})).colon
      {Ideal.Quotient.mk (Ideal.span {t}) z} ↔ t ∣ a*z := by
  rw [Submodule.mem_colon_singleton,Submodule.mem_bot]
  change Ideal.Quotient.mk (Ideal.span {t}) (a*z) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

variable [IsNoetherianRing R] [IsDomain R]

attribute [local instance] support_prime

theorem test (h : ∀ p : Support t,
    algebraMap R (Localization.AtPrime p.val) t ∣
      algebraMap R (Localization.AtPrime p.val) z) : t ∣ z := by
  by_contra hz
  have hne : Ideal.Quotient.mk (Ideal.span {t}) z ≠ 0 := by
    rwa [Ne,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  obtain ⟨P,hp,hl⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hne
  have := hp.isPrime
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hi : Function.Injective f := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  obtain ⟨v,hv⟩ := h ⟨P,hp⟩
  obtain ⟨⟨y,a⟩,he⟩ := IsLocalization.surj P.primeCompl v
  apply a.property
  apply hl
  rw [annihilates]
  refine ⟨y,hi ?_⟩
  rw [mul_comm,_root_.map_mul,_root_.map_mul]
  change f z = f t * v at hv
  rw [hv,mul_assoc]
  exact congrArg (f t * ·) he

variable [IsIntegrallyClosed R]

theorem escaping (ht : t ≠ 0) (hz : ¬ t ∣ z)
    (hp : ∀ a : R, a ∈ P ↔ t ∣ a*z) : ∃ a ∈ P, ∃ b ∉ P, a*z = t*b := by
  by_contra! hg
  let K := FractionRing R
  let f := algebraMap R K
  let W := Submodule.map (Algebra.linearMap R K) P
  have hft : f t ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ht
  have hw : W ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨f t,?_,hft⟩
    exact ⟨t,(hp t).mpr (dvd_mul_right _ _),rfl⟩
  have hs : ∀ y ∈ W, (f z / f t) • y ∈ W := by
    rintro y ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := (hp a).mp ha
    have hbp : b ∈ P := by by_contra h; exact hg a ha b h hb
    refine ⟨b,hbp,?_⟩
    change f b = f z / f t * f a
    rw [div_mul_eq_mul_div,eq_div_iff hft,← map_mul,← map_mul,mul_comm b,mul_comm z,hb]
  have h := isIntegral_of_smul_mem_submodule W hw
    (Submodule.FG.map _ (IsNoetherian.noetherian _)) (f z / f t) hs
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  apply hz
  refine ⟨b,IsFractionRing.injective R K ?_⟩
  rw [map_mul,hb]
  exact (mul_div_cancel₀ _ hft).symm

theorem support_dvr (ht : t ≠ 0) (p : Support t) :
    IsDiscreteValuationRing (Localization.AtPrime p.val) := by
  obtain ⟨hp,z,hz⟩ := isAssociatedPrime_iff.mp (show IsAssociatedPrime p.val
    (R ⧸ Ideal.span {t}) from p.property)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  have he (a : R) : a ∈ p.val ↔ t ∣ a*y := by rw [hz,annihilates]
  have hy : ¬t ∣ y := fun h => hp.one_notMem ((he 1).mpr (by simpa))
  obtain ⟨a,ha,b,hb,hab⟩ := escaping ht hy he
  let A := Localization.AtPrime p.val
  let f := algebraMap R A
  have hf : f t ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective A
    p.val.primeCompl_le_nonZeroDivisors)).mpr ht
  have hn : ¬ IsField A := by
    rw [isField_iff_maximalIdeal_eq]
    intro h
    have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.val t).mpr
      ((he _).mpr (dvd_mul_right _ _))
    rw [h,Ideal.mem_bot] at hm
    exact hf hm
  apply ((IsDiscreteValuationRing.TFAE A hn).out 1 5).mpr
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.val A]
  refine ⟨f a,le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha)))⟩
  intro c hc
  obtain ⟨e,hce⟩ := (he c).mp hc
  have heq : b*c = a*e := by
    apply mul_left_cancel₀ ht
    rw [← mul_assoc,← hab,mul_assoc,mul_comm y, hce,mul_left_comm]
  have hub : IsUnit (f b) := IsLocalization.map_units A
    (⟨b,hb⟩ : p.val.primeCompl)
  change f c ∈ Ideal.span {f a}
  rw [Ideal.mem_span_singleton,← hub.dvd_mul_left,← map_mul,heq,map_mul]
  exact dvd_mul_right _ _

end BoxMoments.Divisors
