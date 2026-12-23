module

public import BoxMoments.Reductions.Frequencies

/-!
# Three necessary congruences for a short period at level five

The edges in cyclic order are p on 12, r on 23 and s on 31.
All primes exceed or equal P. After removing the compulsory powers
from the period the two long coordinates are at most P T in magnitude.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Finset

structure Primes (P p r s : ℕ) : Prop where
  hp : p.Prime
  hr : r.Prime
  hs : s.Prime
  pr : p ≠ r
  ps : p ≠ s
  rs : r ≠ s
  lowP : P ≤ p
  lowR : P ≤ r
  lowS : P ≤ s
  odd : 2 < P

abbrev Parameters := ℕ × ℕ × ℕ

def Side (P : ℕ) := Ico 1 P

def choices (P : ℕ) := Side P ×ˢ (Side P ×ˢ Side P)

def rotate (a : Parameters) : Parameters := (a.2.1,a.2.2,a.1)

def Window (P T : ℕ) (x : Triple) :=
  (one x).natAbs ≤ P*T ∧ (two x).natAbs ≤ P*T ∧ (three x).natAbs ≤ T

structure Tests (p r s : ℕ) (a : Parameters) (x : Triple) : Prop where
  center : (s:ZMod (p^2))^4 * one x = (1-p:ZMod (p^2))*a.1*r^4*two x
  right : (p:ZMod r)^3 * two x = -(a.2.1:ZMod r)*s^4*three x
  left : (a.2.2:ZMod s)*p^3 * one x = -(r:ZMod s)^4*three x

def Bad (P T p r s : ℕ) (a : Parameters) :=
  ∃ x : Triple, x ≠ 0 ∧ Window P T x ∧ Tests p r s a x

variable {P T p r s : ℕ} {a b : ℕ}

theorem Primes.turn (h : Primes P p r s) : Primes P r s p :=
  ⟨h.hr,h.hs,h.hp,h.rs,h.pr.symm,h.ps.symm,h.lowR,h.lowS,h.lowP,h.odd⟩

theorem Primes.prime_unit {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p ≠ r) :
    IsUnit (p:ZMod r) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_primes hp hr).mpr h)

theorem parameter_unit (hp : p.Prime) (hl : P ≤ p) (ha : a ∈ Side P) : IsUnit (a:ZMod p) := by
  obtain ⟨ha',ha''⟩ := mem_Ico.mp ha
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  exact fun hd => (ha''.trans_le hl).not_ge (Nat.le_of_dvd ha' hd)

theorem diff_unit (hp : p.Prime) (hl : P ≤ p) (ha : a ∈ Side P) (hb : b ∈ Side P)
    (hne : a ≠ b) : IsUnit ((a:ZMod p) - b) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero,sub_ne_zero]
  have ha' := (mem_Ico.mp ha).2.trans_le hl
  have hb' := (mem_Ico.mp hb).2.trans_le hl
  intro he
  apply hne
  simpa only [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val he

theorem square_unit {x : ℕ} (h : IsUnit (x:ZMod p)) : IsUnit (x:ZMod (p^2)) := by
  rw [ZMod.isUnit_iff_coprime] at h ⊢
  exact h.pow_right _

theorem diff_square (hp : p.Prime) (hl : P ≤ p) (ha : a ∈ Side P) (hb : b ∈ Side P)
    (hne : a ≠ b) : IsUnit ((a:ZMod (p^2)) - b) := by
  have hu := diff_unit hp hl ha hb hne
  have hv : IsUnit (((a:ℤ)-b:ℤ):ZMod p) := by simpa using hu
  simpa using Reductions.Grid.unit2 hv

end BoxMoments.Obstruction
