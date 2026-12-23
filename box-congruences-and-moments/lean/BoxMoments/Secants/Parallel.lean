module

public import BoxMoments.Secants.Direction

/-!
# The same rational slope for secants from different fibres

The smaller modulus fixes the two coefficients of the linear relation.
The determinant of two divided secants is too small for a nonzero
multiple of that modulus.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q p r H K n : ℕ} {a b : ℤ} {c d : ZMod q} {x y : Pt} {E : Points}

theorem slope {R : Type*} [CommRing R] {a b u v w z : R} (hb : IsUnit b)
    (h : a*u + b*v = 0) (h' : a*w + b*z = 0) : u*z = w*v := by
  apply hb.mul_right_inj.mp
  linear_combination u*h' - w*h

namespace Direction

variable (X : Direction p r H K c d x) (Y : Direction p r H K c d y)

theorem relation (hn : n ∣ testMod p r) :
    (linX c x : ZMod n)*X.u + (linY d x : ZMod n)*X.v = 0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((Int.ofNat_dvd.mpr hn).trans X.line)
  simpa only [Int.cast_mul,Int.cast_add] using h

theorem bound :
    step p r ^ 2 * (X.u*Y.v).natAbs < H*K := by
  have h := Nat.mul_lt_mul_of_lt_of_le X.shortX Y.shortY.le (Nat.zero_lt_of_lt Y.shortY)
  rw [Int.natAbs_mul]
  exact lt_of_eq_of_lt (by ring) h

theorem close (U : Sixth p r q) (hv : H*K ≤ q) :
    (X.u*Y.v - Y.u*X.v).natAbs < base p r := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (step p r ^ 2))
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)) ?_
  rw [Nat.mul_add]
  have h := Nat.add_lt_add (X.bound Y) (Y.bound X)
  exact h.trans ((show H*K+H*K ≤ q*2 by omega).trans_lt U.small)

variable [NeZero q]

theorem parallel (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hx : x ∈ E) (hy : y ∈ E) : X.u*Y.v = Y.u*X.v := by
  have h := P.classes x hx y hy
  have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h.1
  have h₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h.2
  have hf : (linX c x : ZMod (base p r)) = linX c y := by
    simp only [linX,Int.cast_mul,Int.cast_pow,h₂]
  have hg : (linY d x : ZMod (base p r)) = linY d y := by
    simp only [linY,Int.cast_mul,Int.cast_pow,h₁]
  have hh := X.relation (Sixth.large p r)
  rw [hf,hg] at hh
  have hu := red_input U.base_dvd ((P.at_point hy rfl).unitR P.second)
  have he := slope hu hh (Y.relation (Sixth.large p r))
  have hd : (base p r:ℤ) ∣ X.u*Y.v - Y.u*X.v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,he,sub_self]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by rw [Int.natAbs_natCast]; exact X.close Y U P.area))

end Direction

end BoxMoments.Secants
