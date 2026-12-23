module

public import BoxMoments.Secants.Linear

/-!
# Elimination for three points in one reciprocal fibre

Multiplication by the two first differences gives an extra factor
of the class modulus D. After collinearity this factor survives in a
product of three differences.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q D H K : ℕ} [NeZero q] {c d t : ZMod q} {x y z : Pt} {a b : ℤ}

theorem elimination (hx : At c d t x) (hy : At c d t y) (hz : At c d t z)
    (hs : Same D x y) (hr : Same D x z) :
    (↑(q*D):ℤ) ∣ quad t x*(y.1-x.1)*(z.1-x.1)*(y.2-z.2) - linY d x*det x y z := by
  rw [Nat.cast_mul]
  have h := dvd_sub (mul_dvd_mul (hx.secant hy) hr.1) (mul_dvd_mul (hx.secant hz) hs.1)
  convert! h using 1
  unfold test det
  ring

omit [NeZero q] in
theorem depth_quad (x : Pt) (t : ZMod q) : (depth t:ℤ) ∣ quad t x :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _) _

theorem det_dvd (hx : At c d t x) (hy : At c d t y) (hz : At c d t z) (hd : IsUnit d)
    (hs : Same D x y) (hr : Same D x z) (hv : q ∣ depth t * D^3) :
    (q:ℤ) ∣ det x y z := by
  have he := (Int.ofNat_dvd.mpr (dvd_mul_right q D)).trans (elimination hx hy hz hs hr)
  have hyz : (D:ℤ) ∣ y.2-z.2 := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hs.2 hr.2
  have h := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (depth_quad x t) hs.1) hr.1) hyz
  rw [show (depth t:ℤ)*D*D*D = ↑(depth t * D^3) by push_cast; ring] at h
  apply cancel (hx.unitR hd)
  exact (dvd_sub_right ((Int.ofNat_dvd.mpr hv).trans h)).mp he

/-- All three points are in a common box. The last hypothesis expresses
the entire prime-by-prime condition for the area step. -/
theorem triple (hx : At c d t x) (hy : At c d t y) (hz : At c d t z) (hd : IsUnit d)
    (hs : Same D x y) (hr : Same D x z)
    (hi : Inside a b H K x) (hj : Inside a b H K y) (hk : Inside a b H K z)
    (hh : H*K ≤ q) (hD : D ∣ q) (hv : q ∣ depth t * D^3) :
    (↑(q*D):ℤ) ∣ (t.val:ℤ)*(y.1-x.1)*(z.1-x.1)*(y.2-z.2) := by
  have he := elimination hx hy hz hs hr
  rw [collinear hi hj hk hh (det_dvd hx hy hz hd hs hr hv),mul_zero,sub_zero] at he
  apply cancel_pair (a := x.1*x.2) (by rw [Int.cast_mul]; exact hx.left.mul hx.right)
    (dvd_refl q) hD
  convert he using 1
  unfold quad
  ring

end BoxMoments.Secants
