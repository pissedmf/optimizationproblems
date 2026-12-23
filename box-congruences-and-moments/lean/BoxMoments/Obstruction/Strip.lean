module

public import BoxMoments.Obstruction.Mixed

/-!
# Necessary congruences on the rescaled period
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods

structure Single (p r s : ℕ) (a : Parameters) (w : Triple) : Prop where
  center : (law p s r a.1 1).Period (p^4) (one w) (two w)
  right : (law r p s a.2.1 (-1)).Period (r^4) (two w) (three w)
  left : (law s r p a.2.2 (-1)).Period (s^4) (three w) (one w)

structure Scaled (p r s : ℕ) (w x : Triple) : Prop where
  first : one w = (p:ℤ)^2*s^3*one x
  second : two w = (p:ℤ)^2*r^3*two x
  third : three w = (r:ℤ)^3*s^3*three x

variable {P T p r s : ℕ} {a : Parameters} {x w : Triple}

theorem factor {p s i j : ℕ} {z : ℤ} (hp : p.Prime) (hs : s.Prime) (hn : p ≠ s)
    (ha : (↑(p^i):ℤ) ∣ z) (hb : (↑(s^j):ℤ) ∣ z) :
    ∃ u : ℤ, z = (p:ℤ)^i*s^j*u := by
  have hh := ((((Nat.coprime_primes hp hs).mpr hn).pow_left i).pow_right j).isCoprime.mul_dvd ha hb
  rw [Nat.cast_pow,Nat.cast_pow] at hh
  exact hh

theorem Single.scaled (h : Primes P p r s) (hw : Single p r s a w) :
    ∃ x, Scaled p r s w x := by
  have hp := main_steps h.hp h.hr h.hs h.pr h.ps hw.center
  have hr := outer_steps h.hr (h.odd.trans_le h.lowR) h.hs h.hp h.rs h.pr.symm hw.right
  have hs := outer_steps h.hs (h.odd.trans_le h.lowS) h.hp h.hr h.ps.symm h.rs.symm hw.left
  obtain ⟨x,hx⟩ := factor h.hp h.hs h.ps hp.1 hs.2
  obtain ⟨y,hy⟩ := factor h.hp h.hr h.pr hp.2 hr.1
  obtain ⟨z,hz⟩ := factor h.hr h.hs h.rs hr.2 hs.1
  exact ⟨(x,y,z),hx,hy,hz⟩

theorem Single.tests (h : Primes P p r s) (hw : Single p r s a w) (hx : Scaled p r s w x) :
    Tests p r s a x := by
  constructor
  · have hh := hw.center.linear (pow_pos h.hp.pos 2) (by ring : p^4 = p^2*p^2)
      (x := (s:ℤ)^3*one x) (y := (r:ℤ)^3*two x)
      (by rw [hx.first,Nat.cast_pow,mul_assoc]) (by rw [hx.second,Nat.cast_pow,mul_assoc])
    simp only [law,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_sub,Int.cast_one,
      Int.cast_natCast] at hh
    linear_combination -hh
  · have hh := hw.right.linear (pow_pos h.hr.pos 3) (by ring : r^4 = r^3*r)
      (x := (p:ℤ)^2*two x) (y := (s:ℤ)^3*three x)
      (by rw [hx.second,Nat.cast_pow]; ring) (by rw [hx.third,Nat.cast_pow,mul_assoc])
    simp only [law,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_sub,Int.cast_one,
      Int.cast_natCast,ZMod.natCast_self] at hh
    linear_combination -hh
  have hh := hw.left.linear (pow_pos h.hs.pos 3) (by ring : s^4 = s^3*s)
    (x := (r:ℤ)^3*three x) (y := (p:ℤ)^2*one x)
    (by rw [hx.third,Nat.cast_pow]; ring) (by rw [hx.first,Nat.cast_pow]; ring)
  simp only [law,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_sub,Int.cast_one,
    Int.cast_natCast,ZMod.natCast_self] at hh
  linear_combination -hh

end BoxMoments.Obstruction
