module

public import BoxMoments.Surface.Orders
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Prime divisors meeting the affine chart

The complement of infinity has coordinate ring ℂ[x₁,x₂,x₃].
Use its height-one prime ideals as the horizontal prime divisors.
A generator has multiplicity one at its own prime and zero at
every other one.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Surface.Boundary

open UniqueFactorizationMonoid

abbrev Horizontal := {P : Ideal Affine // P.IsPrime ∧ P.height = 1}

namespace Horizontal

variable (P : Horizontal)

theorem principal : ∃ f : Affine, Prime f ∧ P.val = Ideal.span {f} := by
  let _ : P.val.IsPrime := P.property.1
  have h := P.val.ne_bot_of_height_eq_one P.property.2
  obtain ⟨f,hf,hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot P.property.1 h
  exact ⟨f,hp,P.val.eq_span_singleton_of_height_eq_one P.property.2 hf hp⟩

def equation := P.principal.choose

theorem prime : Prime P.equation := P.principal.choose_spec.1

theorem span : P.val = Ideal.span {P.equation} := P.principal.choose_spec.2

theorem eq_of_dvd (Q : Horizontal) (h : P.equation ∣ Q.equation) : P = Q :=
  Subtype.ext (P.span.trans ((Ideal.span_singleton_eq_span_singleton.mpr
    ((P.prime.irreducible.dvd_irreducible_iff_associated Q.prime.irreducible).mp h)).trans
      Q.span.symm))

def mult (f : Affine) (P : Horizontal) := multiplicity P.equation f

theorem self : mult P.equation P = 1 :=
  multiplicity_self (FiniteMultiplicity.of_prime_left P.prime P.prime.ne_zero)

theorem other {P Q : Horizontal} (h : Q ≠ P) : mult P.equation Q = 0 :=
  multiplicity_eq_zero_of_not_dvd (fun he => h (Q.eq_of_dvd P he))

theorem finite {f : Affine} (hf : f ≠ 0) : (Function.support (mult f)).Finite := by
  classical
  let _ : StrongNormalizationMonoid Affine := Classical.choice inferInstance
  let ideals := fun g : Affine => Ideal.span {g}
  have h : (ideals '' ((normalizedFactors f).toFinset : Set Affine)).Finite :=
    (normalizedFactors f).toFinset.finite_toSet.image _
  apply (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  intro Q hQ
  have hd := not_not.mp (mt multiplicity_eq_zero_of_not_dvd hQ)
  obtain ⟨g,hg,ha⟩ := exists_mem_normalizedFactors_of_dvd hf (prime Q).irreducible hd
  exact ⟨g,Multiset.mem_toFinset.mpr hg,
    (Ideal.span_singleton_eq_span_singleton.mpr ha.symm).trans (span Q).symm⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem isolate (v : Horizontal → E) :
    ∑ᶠ Q, (mult P.equation Q:ℝ) • v Q = v P := by
  rw [finsum_eq_single _ P, P.self,Nat.cast_one,one_smul]
  exact fun Q hQ => by rw [other hQ,Nat.cast_zero,zero_smul]

end Horizontal

end BoxMoments.Surface.Boundary
