module

public import BoxMoments.Obstruction.Safe
public import BoxMoments.Conflicts.Digits

/-!
# Realizing the selected parameters by units and coefficients

For list one prescribe x and the coefficient at the powers of p,r,s.
The next two lists are obtained by cycling the data.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Finset Pairing

variable {P p r s q a : ℕ}

theorem crt {m n k : ℕ} (hm : m.Coprime n) (hn : m.Coprime k) (hk : n.Coprime k)
    (a b c : ℕ) :
    ∃ x : ℕ, (x:ZMod m) = a ∧ (x:ZMod n) = b ∧ (x:ZMod k) = c := by
  obtain ⟨y,hb,hc⟩ := Nat.chineseRemainder hk b c
  obtain ⟨x,ha,h⟩ := Nat.chineseRemainder (hm.mul_right hn) a y
  exact ⟨x,(ZMod.natCast_eq_natCast_iff _ _ _).mpr ha,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((h.of_dvd (dvd_mul_right _ _)).trans hb),
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((h.of_dvd (dvd_mul_left _ _)).trans hc)⟩

theorem Primes.crt5 (h : Primes P p r s) (a b c : ℕ) :
    ∃ x : ℕ, (x:ZMod (p^5)) = a ∧ (x:ZMod (r^5)) = b ∧ (x:ZMod (s^5)) = c :=
  crt ((((Nat.coprime_primes h.hp h.hr).mpr h.pr).pow_left _).pow_right _)
    ((((Nat.coprime_primes h.hp h.hs).mpr h.ps).pow_left _).pow_right _)
    ((((Nat.coprime_primes h.hr h.hs).mpr h.rs).pow_left _).pow_right _) _ _ _

theorem unit5 (hp : p.Prime) (hl : P ≤ p) (ha : a ∈ Side P) :
    IsUnit (a:ZMod (p^5)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((ZMod.isUnit_iff_coprime _ _).mp (parameter_unit hp hl ha)).pow_right _

theorem local_coprime {m x y : ℕ} (he : (x:ZMod m) = y) (hu : IsUnit (y:ZMod m)) :
    x.Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (he.symm ▸ hu)

structure Entry (q p r s a : ℕ) (x : ℤ) (c : ZMod q) : Prop where
  unit : IsUnit (x:ZMod q)
  order : addOrderOf c = p^5*s^5
  xp : (x:ZMod (p^5)) = a
  xr : (x:ZMod (r^5)) = 1
  xs : (x:ZMod (s^5)) = 1
  cp : red (p^5) c = a
  cr : red (r^5) c = 0
  cs : red (s^5) c = (s:ZMod (s^5))-1

theorem entry [NeZero q] (h : Primes P p r s) (hq : q = p^5*r^5*s^5)
    (ha : a ∈ Side P) : ∃ (x : ℤ) (c : ZMod q), Entry q p r s a x c := by
  obtain ⟨x,hp,hr,hs⟩ := h.crt5 a 1 1
  obtain ⟨c,hu,hv,hw⟩ := h.crt5 a 0 (s-1)
  have ha' := unit5 h.hp h.lowP ha
  have hm : IsUnit ((s-1:ℕ):ZMod (s^5)) :=
    unit5 h.hs le_rfl (mem_Ico.mpr (by have := h.hs.two_le; omega))
  have hx : x.Coprime q := by
    rw [hq]
    exact ((local_coprime hp ha').mul_right (local_coprime hr (by simp))).mul_right
      (local_coprime hs (by simp))
  have hd : p^5*r^5 ∣ q := hq.symm ▸ dvd_mul_right _ _
  have he : s^5 ∣ q := hq.symm ▸ dvd_mul_left _ _
  refine ⟨x,c,by simpa only [Int.cast_natCast,ZMod.isUnit_iff_coprime] using hx,?_,
    by simpa using hp,by simpa using hr,by simpa using hs,?_,?_,?_⟩
  · have hf : (p^5*s^5).Coprime c :=
      ((local_coprime hu ha').mul_right (local_coprime hw hm)).symm
    have hd' : r^5 ∣ c := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hv)
    have hg : q.gcd c = r^5 := by
      rw [hq,mul_right_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd hf hd'
    rw [ZMod.addOrderOf_coe c (NeZero.ne q),hg,hq,mul_right_comm,Nat.mul_div_cancel]
    exact pow_pos h.hr.pos _
  · rw [red_eq ((dvd_mul_right _ _).trans hd),map_natCast]
    exact hu
  · rw [red_eq ((dvd_mul_left _ _).trans hd),map_natCast]
    simpa using hv
  rw [red_eq he,map_natCast,hw,Nat.cast_sub h.hs.pos,Nat.cast_one]

end BoxMoments.Obstruction
