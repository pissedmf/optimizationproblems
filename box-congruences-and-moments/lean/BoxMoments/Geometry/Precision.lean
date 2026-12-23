module

public import BoxMoments.Geometry.Entries

/-!
# Local contributions of the difference of two minimum divisors

Use the full common content of the lifted evaluations at the chosen sites.
Lifts with extra divisibility can only increase the available precision.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Geometry

variable {m q : ℕ}

def gain (m : ℕ) (z : ℤ) :=
  ∑ p ∈ m.primeFactors,
    ((m.factorization p - min (m.factorization p) (z.natAbs.factorization p) : ℕ) : ℝ) * Real.log p

theorem log_factors {n : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : n ∣ m) :
    Real.log n = ∑ p ∈ m.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have he : n = ∏ p ∈ m.primeFactors, p ^ n.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans
      (prod_subset (Nat.primeFactors_mono hd hm.ne') ?_)
    intro p hp hx
    have h : ¬p ∣ n := fun hs => hx (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hs,hn.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero]
  conv_lhs => rw [he,Nat.cast_prod]
  have hp (p : ℕ) (h : p ∈ m.primeFactors) :
      ((p ^ n.factorization p : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)
  rw [Real.log_prod hp]
  exact sum_congr rfl fun _ _ => by rw [Nat.cast_pow,Real.log_pow]

theorem gain_eq (hm : 0 < m) {z : ℤ} (hz : z ≠ 0) :
    gain m z = Real.log (addOrderOf (z : ZMod m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have he : addOrderOf (z : ZMod m) = m / Nat.gcd m z.natAbs := by
    rcases Int.natAbs_eq z with h|h
    · conv_lhs => rw [h,Int.cast_natCast,ZMod.addOrderOf_coe _ hm.ne']
    · conv_lhs => rw [h,Int.cast_neg,Int.cast_natCast,addOrderOf_neg,ZMod.addOrderOf_coe _ hm.ne']
  rw [gain,log_factors (addOrderOf_pos _) hm (conductor_dvd _)]
  refine sum_congr rfl fun p _ => ?_
  rw [he,Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hm.ne'
    (Int.natAbs_pos.mpr hz).ne',Finsupp.tsub_apply,Finsupp.inf_apply]

theorem order_le_gain (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) {z : ℤ} (hz : z ≠ 0) :
    Real.log (addOrderOf (z : ZMod q)) ≤ gain m z := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have he := addOrderOf_map_dvd (ZMod.castHom hd (ZMod q)).toAddMonoidHom (z : ZMod m)
  change addOrderOf (ZMod.castHom hd (ZMod q) (z : ZMod m)) ∣ addOrderOf (z : ZMod m) at he
  rw [map_intCast] at he
  rw [gain_eq hm hz]
  exact Real.log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _))
    (Nat.cast_le.mpr (Nat.le_of_dvd (addOrderOf_pos _) he))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

def content (d : ι → ℕ) (x : Fin r → ι → ℤ) (c : Grid.rect d → ℤ) :=
  univ.gcd fun j => ((partials d).eval ∅ (x j) c).natAbs

theorem content_pos {d : ι → ℕ} {x : Fin r → ι → ℤ} {c : Grid.rect d → ℤ}
    (j : Fin r) (h : (partials d).eval ∅ (x j) c ≠ 0) : 0 < content d x c := by
  apply Nat.pos_of_ne_zero
  intro he
  have hm : content d x c ∣ ((partials d).eval ∅ (x j) c).natAbs := gcd_dvd (mem_univ j)
  rw [he,Nat.zero_dvd] at hm
  exact (Int.natAbs_pos.mpr h).ne' hm

theorem dvd_content {d : ι → ℕ} {x : Fin r → ι → ℤ} {c : Grid.rect d → ℤ}
    (h : ∀ j, ((partials d).eval ∅ (x j) c : ZMod q) = 0) :
    q ∣ content d x c := dvd_gcd fun j _ =>
  Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h j))

end BoxMoments.Geometry
