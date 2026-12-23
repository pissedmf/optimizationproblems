module

public import BoxMoments.Patches.Real

/-!
# From local coefficient bounds to integral coefficients

A common denominator restricts the number of primes to test. Translating
and scaling by integers does not introduce new denominator primes.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

def Cleared (M : ℕ) (P : ℚ[X]) := ∃ Q : ℤ[X], liftQ Q = C (M : ℚ) * P

variable {M p : ℕ} {P : ℚ[X]}

theorem integer_of_local (q : ℚ) (h : ∀ p : ℕ, p.Prime → padicNorm p q ≤ 1) :
    (q.num : ℚ) = q := by
  apply (Rat.den_eq_one_iff q).mp
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  have hm : padicNorm p q.num < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (h p hp)).trans_lt
      ((padicNorm.nat_lt_one_iff _).mpr hd)
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,Int.natCast_dvd.mp ((padicNorm.int_lt_one_iff _).mp hm),hd⟩ q.reduced

theorem integral_of_local (h : ∀ p : ℕ, p.Prime → Bounded (padicNorm p) P 1) :
    ∃ Q : ℤ[X], liftQ Q = P := by
  refine ⟨∑ i ∈ P.support, C (P.coeff i).num * X^i, ?_⟩
  rw [liftQ, Polynomial.map_sum]
  refine Eq.trans ?_ (as_sum_support_C_mul_X_pow P).symm
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  simp only [Int.coe_castRingHom, integer_of_local _ (fun p hp => h p hp i)]

theorem Cleared.change (h : Cleared M P) (x r : ℤ) :
    Cleared M (P.comp (affine x r)) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q.comp (C x + C r * X), ?_⟩
  rw [liftQ, map_comp]
  change (liftQ Q).comp _ = _
  rw [hQ, mul_comp,C_comp]
  simp only [affine, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, Int.coe_castRingHom]

theorem Cleared.outside [Fact p.Prime] (h : Cleared M P) (hn : ¬p ∣ M) :
    Bounded (padicNorm p) P 1 := by
  obtain ⟨Q,hQ⟩ := h
  intro i
  have h := padicNorm.of_int (p := p) (Q.coeff i)
  rwa [← lift_coeff, hQ, coeff_C_mul, padicNorm.mul,
    (padicNorm.nat_eq_one_iff _).mpr hn, one_mul] at h

theorem integral_change {s : Finset ℤ} {x : ℤ} (hm : 0 < M) (h : Cleared M P)
    (hx : x ∈ s) (hs : 1 < s.card)
    (hlocal : ∀ p ∈ M.primeFactors, (s : Set ℤ).Pairwise (Joined p P 1)) :
    ∃ Q : ℤ[X], liftQ Q = P.comp (affine x (step s x)) := by
  apply integral_of_local
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : p ∣ M
  · exact step_local hx hs (hlocal p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩))
  · exact (h.change _ _).outside hd

end BoxMoments.Patch
