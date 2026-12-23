module

public import BoxMoments.Obstruction.Period

/-!
# Removing the compulsory powers from a polynomial period
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods

variable {m D n p r s a : ℕ} {F : Law} {x y u v : ℤ}

theorem Law.remove (hd : 0 < D) (he : m = D*n) {k : ℤ}
    (hc : F.C = (D:ℤ)*k) (hu : IsUnit (k:ZMod n)) :
    F.Period m u v ↔ (n:ℤ) ∣ u ∧ (n:ℤ) ∣ v ∧ (m:ℤ) ∣ F.A*u + F.B*v := by
  have hk (b : ℤ) : (m:ℤ) ∣ F.C*b ↔ (n:ℤ) ∣ b := by
    rw [he,Nat.cast_mul,hc,mul_assoc,mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hd.ne'),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul]
    exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm),
      fun h => by rw [h,mul_zero]⟩
  rw [Law.period_iff,hk,hk]

theorem Law.Period.linear (h : F.Period m u v)
    (hd : 0 < D) (he : m = D*n) (hx : u = (D:ℤ)*x) (hy : v = (D:ℤ)*y) :
    (F.A:ZMod n)*x + F.B*y = 0 := by
  have hz := (Law.period_iff.mp h).2.2
  have hm : (n:ℤ) ∣ F.A*x + F.B*y := by
    apply (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hd.ne')).mp
    rw [he,Nat.cast_mul,hx,hy] at hz
    convert! hz using 1
    ring
  simpa only [Int.cast_add,Int.cast_mul] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm

/-- The local representatives of the signed phases are 1 and σ(p−1). -/
def law (p L R a : ℕ) (σ : ℤ) : Law where
  A := -(L:ℤ)
  B := -σ*(p-1:ℤ)*a*R
  C := -(p:ℤ)*(1+σ*(p-1:ℤ))*L*R

theorem raised_unit {k : ℤ} (hu : IsUnit (k:ZMod p)) (n : ℕ) : IsUnit (k:ZMod (p^n)) := by
  rw [Pairing.unit_iff] at hu ⊢
  exact hu.pow_right _

theorem main_steps (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hpr : p ≠ r) (hps : p ≠ s)
    (h : (law p s r a 1).Period (p^4) u v) : (↑(p^2):ℤ) ∣ u ∧ (↑(p^2):ℤ) ∣ v := by
  have hh : (law p s r a 1).C = (↑(p^2):ℤ)*(-(s:ℤ)*r) := by
    simp only [law,Nat.cast_pow]
    ring
  have hu : IsUnit ((-(s:ℤ)*r:ℤ):ZMod p) := by
    simpa using (Primes.prime_unit hs hp hps.symm).neg.mul (Primes.prime_unit hr hp hpr.symm)
  have ht := (Law.remove (pow_pos hp.pos 2) (by ring : p^4 = p^2*p^2) hh (raised_unit hu 2)).mp h
  exact ⟨ht.1,ht.2.1⟩

theorem outer_steps (hp : p.Prime) (ho : 2 < p)
    (hr : r.Prime) (hs : s.Prime) (hpr : p ≠ r) (hps : p ≠ s)
    (h : (law p s r a (-1)).Period (p^4) u v) : (↑(p^3):ℤ) ∣ u ∧ (↑(p^3):ℤ) ∣ v := by
  have hh : (law p s r a (-1)).C = (p:ℤ)*((p-2:ℤ)*s*r) := by
    simp only [law]
    ring
  have hu : IsUnit (((p-2:ℤ)*s*r:ℤ):ZMod p) := by
    have ht : IsUnit (2:ZMod p) := by
      simpa only [Nat.cast_ofNat] using
        parameter_unit hp le_rfl (a := 2) (Finset.mem_Ico.mpr ⟨by decide,ho⟩)
    simpa using (ht.neg.mul (Primes.prime_unit hs hp hps.symm)).mul
      (Primes.prime_unit hr hp hpr.symm)
  have ht := (Law.remove hp.pos (by ring : p^4 = p*p^3) hh (raised_unit hu 3)).mp h
  exact ⟨ht.1,ht.2.1⟩

end BoxMoments.Obstruction
