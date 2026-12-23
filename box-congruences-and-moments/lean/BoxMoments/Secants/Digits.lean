module

public import BoxMoments.Secants.Determinant

/-!
# Three distinct next digits cannot occur

All factors are divided in the integers. The depth divisor h can
be one, including when the target is a unit at the prime tested.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {p k h q D H K : ℕ} {a b : ℤ} {x y z : Pt} {c d t : ZMod q}

theorem product_digit {T X Y Z : ℤ}
    (hp : p.Prime) (hh : 0 < h) (hk : 0 < k)
    (ht : (h:ℤ) ∣ T) (hx : (k:ℤ) ∣ X) (hy : (k:ℤ) ∣ Y) (hz : (k:ℤ) ∣ Z)
    (hd : (↑(h*k^3*p):ℤ) ∣ T*X*Y*Z) (hn : ¬ (↑(h*p):ℤ) ∣ T) :
    (↑(k*p):ℤ) ∣ X ∨ (↑(k*p):ℤ) ∣ Y ∨ (↑(k*p):ℤ) ∣ Z := by
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  obtain ⟨z,rfl⟩ := hz
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [Nat.cast_mul] at hn
  rw [Nat.cast_mul]
  have hv : (p:ℤ) ∣ t*(x*(y*z)) := by
    apply (mul_dvd_mul_iff_left (show (↑(h*k^3):ℤ) ≠ 0 by positivity)).mp
    rw [Nat.cast_mul] at hd
    convert! hd using 1
    push_cast
    ring
  rcases hp'.dvd_mul.mp hv with he | he
  · exact False.elim (hn (mul_dvd_mul_left _ he))
  rcases hp'.dvd_mul.mp he with hx | hy
  · exact Or.inl (mul_dvd_mul_left _ hx)
  exact Or.inr ((hp'.dvd_mul.mp hy).imp (mul_dvd_mul_left _) (mul_dvd_mul_left _))

/-- The target depth equals a multiple of h but not of hp. -/
structure Digit (p k h q D g : ℕ) : Prop where
  prime : p.Prime
  known : k ∣ D
  precision : h*k^2*p ∣ q
  power : h ∣ g
  exact : ¬ h*p ∣ g

variable {g : ℕ} [NeZero q]

omit [NeZero q] in
theorem Digit.dvd (u : Digit p k h q D g) : k*p ∣ q :=
  (show k*p ∣ h*k^2*p from Nat.mul_dvd_mul ((dvd_pow_self k (by decide : 2 ≠ 0)).trans
    (dvd_mul_left _ _)) (dvd_refl p)).trans u.precision

theorem Digit.repeat (u : Digit p k h q D (depth t))
    (hx : At c d t x) (hy : At c d t y) (hz : At c d t z) (hc : IsUnit c) (hd : IsUnit d)
    (hs : Same D x y) (hr : Same D x z) (hw : Same D z y)
    (hi : Inside a b H K x) (hj : Inside a b H K y) (hk : Inside a b H K z)
    (hh : H*K ≤ q) (hD : D ∣ q) (hv : q ∣ depth t * D^3) :
    (↑(k*p):ℤ) ∣ y.1-x.1 ∨ (↑(k*p):ℤ) ∣ z.1-x.1 ∨ (↑(k*p):ℤ) ∣ y.1-z.1 := by
  have hp : h*k^3*p ∣ q*D := by
    rw [show h*k^3*p = h*k^2*p*k by ring]
    exact Nat.mul_dvd_mul u.precision u.known
  have he := (Int.ofNat_dvd.mpr hp).trans (triple hx hy hz hd hs hr hi hj hk hh hD hv)
  have ht : (h:ℤ) ∣ t.val := Int.ofNat_dvd.mpr (u.power.trans (Nat.gcd_dvd_right _ _))
  have hn : ¬ (↑(h*p):ℤ) ∣ t.val := by
    intro h'
    exact u.exact (Nat.dvd_gcd ((Nat.mul_dvd_mul (dvd_mul_right h (k^2)) (dvd_refl p)).trans
      u.precision) (Int.ofNat_dvd.mp h'))
  rw [hz.matching hy hc hd u.dvd]
  exact product_digit u.prime (Nat.pos_of_dvd_of_pos u.power (depth_pos t))
    (Nat.pos_of_dvd_of_pos (u.known.trans hD) (NeZero.pos _)) ht (hs.weaken u.known).1
    (hr.weaken u.known).1 (hw.weaken u.known).2 he hn

end BoxMoments.Secants
