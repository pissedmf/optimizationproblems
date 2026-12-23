module

public import BoxMoments.Pairing.Key

/-!
# Combining prime-power relations without choosing CRT representatives
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

def primary (n p : ℕ) := p ^ n.factorization p

variable {q n r : ℕ} {x y : ℤ} {z w : ℤ × ℤ} {k : Key}

theorem primary_dvd (n p : ℕ) : primary n p ∣ n := Nat.ordProj_dvd _ _

theorem primary_glue (hq : 0 < q) (hn : n ∣ q)
    (h : ∀ p ∈ q.primeFactors, (primary n p : ℤ) ∣ x) : (n : ℤ) ∣ x := by
  have hp := Nat.pos_of_dvd_of_pos hn hq
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hpr hm
  by_cases hz : m = 0
  · simp [hz]
  have hi := Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self p hz).trans (hm.trans hn),hq.ne'⟩
  exact (Nat.pow_dvd_pow p ((hpr.pow_dvd_iff_le_factorization hp.ne').mp hm)).trans
    (Int.natCast_dvd.mp (h p hi))

theorem match_glue (hq : 0 < q) (hr : r ∣ q)
    (h : ∀ p ∈ q.primeFactors, ResidueMatch (primary r p) z w) : ResidueMatch r z w := by
  have hd (p : ℕ) : (primary r p : ℤ) ∣ r := Int.ofNat_dvd.mpr (primary_dvd r p)
  exact ⟨fun he => primary_glue hq hr fun p hp => (h p hp).mp ((hd p).trans he),
    fun he => primary_glue hq hr fun p hp => (h p hp).mpr ((hd p).trans he)⟩

theorem unit_iff (n : ℕ) (x : ℤ) : IsUnit (x : ZMod n) ↔ x.natAbs.Coprime n := by
  rw [← ZMod.isUnit_iff_coprime,← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,Int.cast_neg]
    exact ⟨IsUnit.neg,fun h => by simpa only [neg_neg] using h.neg⟩

theorem unit_glue (hq : 0 < q) (hn : n ∣ q)
    (h : ∀ p ∈ q.primeFactors, IsUnit (x : ZMod (primary n p))) :
    IsUnit (x : ZMod n) := by
  rw [unit_iff]
  by_contra hnot
  obtain ⟨p,hp,hx,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hi := Nat.mem_primeFactors.mpr ⟨hp,hd.trans hn,hq.ne'⟩
  have hpn : p ∣ primary n p := by
    have he := (hp.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos hn hq).ne').mp
      (show p^1 ∣ n by simpa)
    exact dvd_pow_self p (by omega)
  have hu := red_input hpn (h p hi)
  rw [unit_iff] at hu
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hx,dvd_refl p⟩ hu

def Compatible (n : ℕ) (k : Key) (z w : ℤ × ℤ) : Prop :=
  IsUnit (z.1 : ZMod n) ∧ IsUnit (z.2 : ZMod n) ∧
  (z.1 : ZMod n)^k.first * (w.2 : ZMod n)^k.second =
    (w.1 : ZMod n)^k.first * (z.2 : ZMod n)^k.second

theorem compatible_dvd (n : ℕ) (k : Key) (z w : ℤ × ℤ) :
    ((z.1 : ZMod n)^k.first * (w.2 : ZMod n)^k.second =
      (w.1 : ZMod n)^k.first * (z.2 : ZMod n)^k.second) ↔
    (n : ℤ) ∣ w.1^k.first*z.2^k.second - z.1^k.first*w.2^k.second := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rfl

theorem compatible_glue (hq : 0 < q) (hn : n ∣ q)
    (h : ∀ p ∈ q.primeFactors, Compatible (primary n p) k z w) : Compatible n k z w :=
  ⟨unit_glue hq hn (fun p hp => (h p hp).1),unit_glue hq hn (fun p hp => (h p hp).2.1),
    (compatible_dvd _ _ _ _).mpr (primary_glue hq hn fun p hp =>
      (compatible_dvd _ _ _ _).mp (h p hp).2.2)⟩

end BoxMoments.Pairing
