module

public import BoxMoments.Secants.Small

/-!
# Arithmetic of the two sixth powers

The base modulus records both depths. Paired secants are divided
by the step, leaving the larger modulus at which slopes are tested.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

structure Sixth (p r q : ℕ) : Prop where
  first : p.Prime
  second : r.Prime
  odd : 2 < p
  order : p < r
  modulus : q = p^6*r^6

def base (p r : ℕ) := p^2*r^2
def step (p r : ℕ) := p^2*r^3
def testMod (p r : ℕ) := p^4*r^3

namespace Sixth

variable {p r q H K : ℕ} (U : Sixth p r q)
include U

theorem cop : p.Coprime r := separated U.first U.second U.order.ne

theorem pos : 0 < step p r := Nat.mul_pos (pow_pos U.first.pos _) (pow_pos U.second.pos _)

theorem split : q = step p r * testMod p r := by rw [U.modulus,step,testMod]; ring

theorem divides : testMod p r ∣ q := by rw [U.split]; exact dvd_mul_left _ _

omit U in
theorem large (p r : ℕ) : base p r ∣ testMod p r :=
  Nat.mul_dvd_mul (pow_dvd_pow p (by decide)) (pow_dvd_pow r (by decide))

theorem base_dvd : base p r ∣ q := (large p r).trans U.divides

theorem linear : q ∣ p^2 * (base p r)^3 := by
  rw [U.modulus,base]
  exact ⟨p^2,by ring⟩

theorem digit : Digit r (r^2) 1 q (base p r) (p^2) := by
  refine ⟨U.second,dvd_mul_left _ _,?_,one_dvd _,?_⟩
  · rw [show 1*(r^2)^2*r = r^5 by ring,U.modulus]
    exact (pow_dvd_pow r (by decide : 5 ≤ 6)).trans (dvd_mul_left _ _)
  rw [one_mul]
  exact no_dvd U.second (U.cop.symm.pow_right _)

theorem half (hv : H*K ≤ q) : H ≤ step p r * p ∨ K ≤ step p r * p := by
  rw [show step p r * p = p^3*r^3 by unfold step; ring]
  exact small_sixth (hv.trans_eq U.modulus)

theorem unique_side (hv : H*K ≤ q) : H ≤ testMod p r ∨ K ≤ testMod p r := by
  have h : step p r * p ≤ testMod p r := by
    rw [show step p r * p = p^3*r^3 by unfold step; ring,testMod]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right U.first.pos (by decide))
  exact (U.half hv).imp (fun h' => h'.trans h) (fun h' => h'.trans h)

theorem small : q*2 < step p r ^ 2 * base p r := by
  rw [show step p r ^ 2 * base p r = q*r^2 by rw [U.modulus,step,base]; ring]
  have h : 0 < q := by rw [U.modulus]; exact Nat.mul_pos (pow_pos U.first.pos _) (pow_pos U.second.pos _)
  exact Nat.mul_lt_mul_of_pos_left (by nlinarith [U.odd,U.order]) h

end Sixth

end BoxMoments.Secants
