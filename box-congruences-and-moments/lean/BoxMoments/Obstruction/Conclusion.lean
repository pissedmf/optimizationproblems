module

public import BoxMoments.Obstruction.Readings
public import Mathlib.NumberTheory.Bertrand

/-!
# Proposition 13.2, with an explicit margin and no geometric input
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Finset Filter Periods Triples Adelic

variable {P p r s q : ℕ} {C : ℝ}

theorem Law.multiple {u v : ℤ} {m : ℕ} (F : Law) (hu : (m:ℤ) ∣ u) (hv : (m:ℤ) ∣ v) :
    F.Period m u v :=
  Law.period_iff.mpr ⟨dvd_mul_of_dvd_right hu _,dvd_mul_of_dvd_right hv _,
    dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)⟩

theorem nontrivial (h : Primes P p r s) (a : Parameters) (t : Reading) :
    ∃ w, w ≠ 0 ∧ SignedPeriod p r s a t w := by
  let n := p^4*s^4
  have hn : 0 < n := Nat.mul_pos (pow_pos h.hp.pos _) (pow_pos h.hs.pos _)
  refine ⟨(n,0,0),fun hh => Int.natCast_ne_zero.mpr hn.ne' (congrArg one hh),
    Law.multiple _ (Int.ofNat_dvd.mpr (dvd_mul_right _ _)) (dvd_zero _),
    Law.multiple _ (dvd_zero _) (dvd_zero _),
    Law.multiple _ (dvd_zero _) (Int.ofNat_dvd.mpr (dvd_mul_left _ _))⟩

structure Witness (P p r s q : ℕ) (C : ℝ) (a : Parameters) (S : Site q p r s a) : Prop where
  primes : Primes P p r s
  comparable : Comparable P p r s C
  modulus : q = p^5*r^5*s^5
  lengths : 0 < width P
  diagonal : (S.x,S.x) ∈ equalPairs (box (S.lists (width P))) (part S.c univ)
  depths : ∀ t : Reading,
    Site.Exact p (S.target t) (sign t 0) (sign t 1) ∧
    Site.Exact r (S.target t) (sign t 1) (sign t 2) ∧
    Site.Exact s (S.target t) (sign t 2) (sign t 0)
  localP : S.Corresponds
  localR : S.turn.Corresponds
  localS : S.turn.turn.Corresponds
  exists_period : ∀ t, ∃ w, w ≠ 0 ∧ SignedPeriod p r s a t w
  lower : ∀ t : Reading, t ≠ 0 → ∀ w, w ≠ 0 → SignedPeriod p r s a t w →
    root P / (4*C^18) ≤ ratio (width P) p r s w
  areas : ∀ u ∈ ({areaRatio (width P) p r s,areaRatio (width P) r s p,
    areaRatio (width P) s p r} : Set ℝ), (P:ℝ)^((11:ℝ)/6)/(4*C^8) ≤ u

theorem obstruction [NeZero q] (h : Primes P p r s) (hc : Comparable P p r s C)
    (hq : q = p^5*r^5*s^5) (hl : 10 ≤ root P) :
    ∃ (a : Parameters) (S : Site q p r s a), Witness P p r s q C a S := by
  obtain ⟨a,ha,hp,hr,hs⟩ := all_three h (span_lt hl) (room hl)
  obtain ⟨S⟩ := site h hq ha
  refine ⟨a,S,h,hc,hq,width_pos hl,S.diagonal (width_pos hl),S.depths h hq,
    S.corresponds h ha,S.turn.corresponds h.turn (rotate_mem ha),
    S.turn.turn.corresponds h.turn.turn (rotate_mem (rotate_mem ha)),nontrivial h a,
    fun t ht w hw he => period_margin h hc hl (safe_readings hp hr hs t ht w hw he),?_⟩
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl
  · exact pair_margin h hc hl
  · exact pair_margin h.turn hc.turn hl
  exact pair_margin h.turn.turn hc.turn.turn hl

theorem family :
    ∀ᶠ P : ℕ in atTop, ∃ p r s q : ℕ, ∃ (a : Parameters) (S : Site q p r s a),
      Witness P p r s q 8 a S := by
  filter_upwards [large,eventually_gt_atTop 2] with P hl hP
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
  obtain ⟨r,hr,h₃,h₄⟩ := Nat.exists_prime_lt_and_le_two_mul (2*P) (by omega)
  obtain ⟨s,hs,h₅,h₆⟩ := Nat.exists_prime_lt_and_le_two_mul (4*P) (by omega)
  have h : Primes P p r s :=
    ⟨hp,hr,hs,by omega,by omega,by omega,h₁.le,by omega,by omega,hP⟩
  have hc : Comparable P p r s 8 := by
    constructor
    · norm_num
    · exact_mod_cast (show p ≤ 8*P by omega)
    · exact_mod_cast (show r ≤ 8*P by omega)
    exact_mod_cast (show s ≤ 8*P by omega)
  have : NeZero (p^5*r^5*s^5) := ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 5)
    (pow_pos hr.pos 5)) (pow_pos hs.pos 5)).ne'⟩
  exact ⟨p,r,s,_,obstruction h hc rfl hl⟩

end BoxMoments.Obstruction
