module

public import BoxMoments.Pairing.Grouping
public import Mathlib.NumberTheory.Multiplicity

/-!
# Lifting a congruence of powers

At the prime two we record two initial digits. This lets us treat
all positive exponents by the same divisibility statement.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {p n j k s : ℕ} {x y : ℤ}

theorem exponent_nat (hp : p.Prime) (hn : n ≠ 0) :
    emultiplicity p n = ↑(n.factorization p) :=
  emultiplicity_eq_of_dvd_of_not_dvd (Nat.ordProj_dvd _ _)
    (fun hh => (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn).mp hh))

theorem exponent_int (hp : p.Prime) (hn : n ≠ 0) :
    emultiplicity (p : ℤ) (n : ℤ) = ↑(n.factorization p) := by
  rw [emultiplicity_eq_coe,← Int.natCast_pow,← Int.natCast_pow,
    Int.natCast_dvd_natCast,Int.natCast_dvd_natCast]
  exact emultiplicity_eq_coe.mp (exponent_nat hp hn)

theorem lift_power (hp : p.Prime) (hn : n ≠ 0) (hx : ¬(p : ℤ) ∣ x)
    (h : (p : ℤ) ∣ x-y) (h₂ : p = 2 → 4 ∣ x-y)
    (hd : (p : ℤ)^j ∣ x^n-y^n) (he : k + n.factorization p ≤ j) :
    (p : ℤ)^k ∣ x-y := by
  have hmul : emultiplicity (p : ℤ) (x^n-y^n) =
      emultiplicity (p : ℤ) (x-y) + ↑(n.factorization p) := by
    by_cases ht : p = 2
    · subst p
      rw [← exponent_int hp hn]
      simp only [Nat.cast_ofNat] at hx ⊢
      exact Int.two_pow_sub_pow' n (h₂ rfl) hx
    · rw [← exponent_nat hp hn]
      exact Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two ht) h hx n
  rw [pow_dvd_iff_le_emultiplicity,hmul] at hd
  rw [pow_dvd_iff_le_emultiplicity,← ENat.add_le_add_iff_right (ENat.natCast_ne_top (n.factorization p)),
    ← ENat.natCast_add]
  exact (ENat.natCast_le_natCast.mpr he).trans hd

theorem lift_digit (hp : p.Prime) (hn : n ≠ 0) (hx : ¬(p : ℤ) ∣ x)
    (h : (p : ℤ) ∣ x-y) (h₂ : p = 2 → 4 ∣ x-y)
    (hd : (p : ℤ)^j ∣ x^n-y^n) (he : n.factorization p < s) (hs : s ≤ j) :
    (p : ℤ)^(j+1) ∣ (p : ℤ)^s * (x-y) := by
  have hl := lift_power (k := j+1-s) hp hn hx h h₂ hd (by omega)
  conv_lhs => rw [show j+1 = s+(j+1-s) by omega,pow_add]
  exact mul_dvd_mul (dvd_refl _) hl

theorem square_loss (hp : p.Prime) (hx : ¬(p : ℤ) ∣ x)
    (h : (p : ℤ) ∣ x-y) (h₂ : p = 2 → 4 ∣ x-y)
    (hd : (p : ℤ)^(k+1) ∣ x^2-y^2) : (p : ℤ)^k ∣ x-y := by
  apply lift_power hp (by decide : (2 : ℕ) ≠ 0) hx h h₂ hd
  by_cases ht : p = 2
  · subst p
    rw [hp.factorization_self]
  · have hn : ¬p ∣ 2 := fun hh => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    omega

end BoxMoments.Pairing.Local
