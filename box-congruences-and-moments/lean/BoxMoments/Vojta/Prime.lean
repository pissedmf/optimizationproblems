module

public import BoxMoments.Vojta.Field

/-!
# Prime norms over a degree-one field

In degree one the norm of a prime ideal is prime and determines the ideal.
In particular the sum over the upstream height-one spectrum cannot
count a rational prime twice.
-/

@[expose] public section

noncomputable section

open NumberField OAI.NumberTheory.Vojta IsDedekindDomain

namespace BoxMoments.Vojta

section

variable {F : Type} [Field F] [NumberField F]

theorem norm_prime (h : Module.finrank ℚ F = 1) (w : Primes F) :
    Nat.Prime w.asIdeal.absNorm := by
  have := w.isMaximal
  obtain ⟨p, _, _, hp, hpr, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hp)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h, pow_one] at hdiv
  rcases hpr.eq_one_or_self_of_dvd _ hdiv with h1 | he
  · exact (w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)).elim
  · exact he.symm ▸ hpr

theorem span_prime (h : Module.finrank ℚ F = 1) (w : Primes F) :
    Ideal.span {(w.asIdeal.absNorm : 𝓞 F)} = w.asIdeal := by
  have hp := norm_prime h w
  have hp' : (Ideal.span {(w.asIdeal.absNorm : 𝓞 F)}).IsPrime := by
    refine Ideal.isPrime_of_irreducible_absNorm ?_
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h, pow_one,
      Nat.irreducible_iff_nat_prime]
  have hne : Ideal.span {(w.asIdeal.absNorm : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  exact (hp'.isMaximal hne).eq_of_le w.isPrime.ne_top
    (Ideal.span_singleton_absNorm_le _)

theorem norm_injective (h : Module.finrank ℚ F = 1) :
    Function.Injective (fun w : Primes F => w.asIdeal.absNorm) := by
  intro v w he
  apply HeightOneSpectrum.ext
  change v.asIdeal.absNorm = w.asIdeal.absNorm at he
  exact (span_prime h v).symm.trans (by rw [he, span_prime h w])

end

end BoxMoments.Vojta
