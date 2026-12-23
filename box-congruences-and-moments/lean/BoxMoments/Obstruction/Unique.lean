module

public import BoxMoments.Obstruction.Tests

/-!
# A nonzero candidate excludes at most one central parameter

No division by a possibly nonunit period entry is needed. The
difference of two distinct parameters is a unit even modulo p².
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Finset

variable {P T p r s : ℕ} {a a' b c : ℕ} {x : Triple}

theorem to_zero {n : ℕ} {t : ℤ} (hl : t.natAbs < n) (hz : (t:ZMod n) = 0) : t = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    (by simpa using hl)

theorem factor_unit (p : ℕ) : IsUnit (1 - p : ZMod (p^2)) := by
  have hu : IsUnit (((1:ℤ)-p:ℤ):ZMod p) := by simp
  simpa using Reductions.Grid.unit2 hu

theorem Tests.unique (h : Primes P p r s) (ht : T < P)
    (ha : a ∈ Side P) (ha' : a' ∈ Side P) (hb : b ∈ Side P)
    (hx : x ≠ 0) (hw : Window P T x)
    (hu : Tests p r s (a,b,c) x) (hv : Tests p r s (a',b,c) x) : a = a' := by
  by_contra hne
  have h₀ : P*T < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_le_of_lt h.lowP (ht.trans_le h.lowP) h.hp.pos
  have h₁ := Primes.prime_unit h.hr h.hp h.pr.symm
  have h₂ := Primes.prime_unit h.hs h.hp h.ps.symm
  have h₃ := Primes.prime_unit h.hs h.hr h.rs.symm
  have hd := ((factor_unit p).mul (diff_square h.hp h.lowP ha ha' hne)).mul
    ((square_unit h₁).pow 4)
  have hy : (two x:ZMod (p^2)) = 0 := by
    apply hd.mul_left_cancel
    rw [mul_zero]
    rw [mul_sub,sub_mul,sub_mul]
    exact sub_eq_zero.mpr (hu.center.symm.trans hv.center)
  have hx' : (one x:ZMod (p^2)) = 0 := by
    apply ((square_unit h₂).pow 4).mul_left_cancel
    rw [hu.center,hy,mul_zero,mul_zero]
  have hzy := to_zero (hw.2.1.trans_lt h₀) hy
  have hz : (three x:ZMod r) = 0 := by
    apply ((parameter_unit h.hr h.lowR hb).neg.mul (h₃.pow 4)).mul_left_cancel
    rw [← hu.right,hzy,Int.cast_zero,mul_zero,mul_zero]
  exact hx (Prod.ext (to_zero (hw.1.trans_lt h₀) hx')
    (Prod.ext hzy (to_zero ((hw.2.2.trans_lt ht).trans_le h.lowR) hz)))

end BoxMoments.Obstruction
