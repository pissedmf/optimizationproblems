module

public import BoxMoments.Vojta.Vertical

/-!
# Finitely many reductions and the canonical fixed-pair inequality

The closed image on the base misses the generic point. Clear the denominator
of one nonzero defining equation. Every reduction to the boundary then
lies above a prime dividing its numerator, irrespective of the chosen lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped nonZeroDivisors Classical

namespace BoxMoments.Vojta.Choices

local instance : NumberField ground := NumberField.of_module_finite ℚ ground

theorem nat_mem {A : Type} [CommRing A] {z : ℤ} {p : Ideal A} (h : (z : A) ∈ p) :
    (z.natAbs : A) ∈ p := by
  rcases Int.natAbs_eq z with e | e
  · rwa [e, Int.cast_natCast] at h
  · rw [e, Int.cast_neg, Int.cast_natCast] at h
    simpa using p.neg_mem h

variable (B : Choices)

theorem equation (x : B.Point) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ B.badBase x, (n : integers B.M.S₀) ∈ p.asIdeal := by
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp (B.closed x)
  have hv := B.vertical x
  rw [hs] at hv
  have hv := mt (PrimeSpectrum.mem_zeroLocus _ s).mpr hv
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp hv
  have h0 : a ≠ 0 := by
    intro e
    apply hn
    rw [e]
    exact Ideal.zero_mem _
  have hq : a.val ≠ 0 := fun e => h0 (Subtype.ext e)
  refine ⟨a.val.num.natAbs, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq), ?_⟩
  intro p hp
  rw [hs, PrimeSpectrum.mem_zeroLocus] at hp
  have he : (a.val.den : integers B.M.S₀) * a = ↑a.val.num := by
    apply (show Function.Injective (integers B.M.S₀).val from fun _ _ h => Subtype.ext h)
    rw [map_mul, map_natCast, map_intCast]
    exact Rat.den_mul_eq_num a.val
  apply nat_mem
  rw [← he]
  exact p.asIdeal.mul_mem_left _ (hp ha)

theorem norm_dvd {A : Type} [CommRing A] {w : Primes ground} {n : ℕ}
    (f : sp (dvr w) ⟶ sp A) (h : (n : A) ∈ (supp f).asIdeal) :
    w.asIdeal.absNorm ∣ n := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective f
  have h' : g.hom (n : A) ∈ IsLocalRing.maximalIdeal (dvr w) := h
  rw [map_natCast] at h'
  have hv := (Valuation.mem_maximalIdeal_iff ground (w.valuation ground)).mp h'
  have hi : (n : 𝓞 ground) ∈ w.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ground)]
    simpa using hv
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, degree, pow_one] at hdiv

theorem finiteReduction : B.FiniteReduction := by
  intro x
  obtain ⟨n,hpos,h⟩ := B.equation x
  apply Set.Finite.of_finite_image _ (norm_injective degree).injOn
  apply n.divisors.finite_toSet.subset
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨y,hy⟩ := B.contains x hw
  exact Nat.mem_divisors.mpr ⟨norm_dvd y (h _ hy),hpos⟩

abbrev normalized (S : Finset ℕ) := B.pair B.finiteReduction S

theorem normalized_count (x : B.Point) :
    (B.normalized ∅).count x = count B.M B.D.support (B.base x ground) :=
  B.exact_count B.finiteReduction x

theorem from_upstream (v : TruncatedHeightInequality) (S : Finset ℕ) :
    (B.normalized S).inequality :=
  B.fixed B.finiteReduction v S

end BoxMoments.Vojta.Choices
