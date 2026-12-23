module

public import BoxMoments.Secants.Branches

/-!
# Sizes and coprimality in the two-prime tests
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q H K p r R n i j : ℕ} {c d : ZMod q}

theorem full (hc : IsUnit c) (hd : IsUnit d) : Full c d := by
  rw [Full,conductor_unit hc,conductor_unit hd,Nat.lcm_self]

theorem short (hv : H*K ≤ R^2) : H ≤ R ∨ K ≤ R := by
  by_contra! h
  rw [sq] at hv
  exact hv.not_gt (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt h.1) h.2 (Nat.zero_lt_of_lt h.1))

theorem small_third (hv : H*K ≤ p^3*r^3) (ho : r ≤ p) :
    H ≤ p*p*r ∨ K ≤ p*p*r := by
  apply short
  exact hv.trans (calc
    _ = p^3*r^2*r := by ring
    _ ≤ p^3*r^2*p := Nat.mul_le_mul_left _ ho
    _ = _ := by ring)

theorem small_fourth (hv : H*K ≤ p^3*r^4) (hp : 0 < p) :
    H ≤ p*p*(r*r) ∨ K ≤ p*p*(r*r) := by
  apply short
  exact hv.trans (calc
    _ ≤ p^4*r^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
    _ = _ := by ring)

theorem small_sixth (hv : H*K ≤ p^6*r^6) :
    H ≤ p^3*r^3 ∨ K ≤ p^3*r^3 := by
  apply short
  convert hv using 1
  ring

theorem separated (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) : p.Coprime r :=
  (Nat.coprime_primes hp hr).mpr hn

theorem no_dvd (hp : p.Prime) (h : p.Coprime r) : ¬ p ∣ r :=
  (Nat.Prime.coprime_iff_not_dvd hp).mp h

theorem first_test (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) (hq : p^3 ∣ q) :
    Digit p p 1 q (p*r) r := by
  refine ⟨hp,dvd_mul_right _ _,?_,one_dvd _,?_⟩
  · rwa [show 1*p^2*p = p^3 by ring]
  rw [one_mul]
  exact no_dvd hp (separated hp hr hn)

theorem second_test (hr : r.Prime) (hq : r^4 ∣ q) : Digit r r r q (p*r) r := by
  refine ⟨hr,dvd_mul_left _ _,?_,dvd_refl _,?_⟩
  · rwa [show r*r^2*r = r^4 by ring]
  exact fun h => (show r < r*r by nlinarith [hr.one_lt]).not_ge (Nat.le_of_dvd hr.pos h)

theorem two_divisors (hp : p^i ∣ q) (hr : r^j ∣ q) (h : p.Coprime r) :
    p^i*r^j ∣ q :=
  (h.pow i j).mul_dvd_of_dvd_of_dvd hp hr

end BoxMoments.Secants
