module

public import BoxMoments.Secants.Small
public import BoxMoments.Triples.Design

/-!
# The depth patterns at p³r³ and p³r⁴

At an odd prime, only depth one can require the area argument.
If each reading has such a prime, their gcd forces the exact two
opposite depths. At two we can discard one digit.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

structure Moduli (p r q : ℕ) : Prop where
  first : p.Prime
  second : r.Prime
  distinct : p ≠ r
  shape : Small p r q

def Bad (p g : ℕ) := p ≠ 2 ∧ g.factorization p = 1

def Good (q g : ℕ) := ∀ p ∈ q.primeFactors, ¬ Bad p g

namespace Moduli

variable {p r q g l : ℕ} (U : Moduli p r q)
include U

theorem large : 1 < q := by
  have h := U.shape.active
  have hq : 0 < q := by
    rcases U.shape with ⟨he,_⟩ | he <;> rw [he] <;>
      exact Nat.mul_pos (pow_pos U.first.pos _) (pow_pos U.second.pos _)
  exact U.first.one_lt.trans_le (Nat.le_of_dvd hq ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h))

theorem factors : q.primeFactors = {p,r} := by
  rcases U.shape with ⟨he,_⟩ | he <;> rw [he,
    Nat.primeFactors_mul (pow_ne_zero _ U.first.ne_zero) (pow_ne_zero _ U.second.ne_zero),
    Nat.primeFactors_pow _ (by decide),Nat.primeFactors_pow _ (by decide),
    U.first.primeFactors,U.second.primeFactors] <;> rfl

theorem levels : q.factorization p = 3 ∧ q.factorization r ∈ ({3,4} : Finset ℕ) := by
  rcases U.shape with ⟨he,_⟩ | he <;> rw [he,
    Nat.factorization_mul (pow_ne_zero _ U.first.ne_zero) (pow_ne_zero _ U.second.ne_zero),
    U.first.factorization_pow, U.second.factorization_pow] <;>
    simp [Finsupp.single_eq_of_ne U.distinct,Finsupp.single_eq_of_ne (Ne.symm U.distinct)]

theorem range (hl : l ∈ q.primeFactors) : 3 ≤ q.factorization l ∧ q.factorization l ≤ 4 := by
  have h := U.levels
  simp only [U.factors,mem_insert,mem_singleton] at hl h
  rcases hl with rfl | rfl <;> omega

theorem price : Pairing.overhead q ≤ 3200 := by
  have hq := Nat.zero_lt_of_lt U.large
  have hr := U.range (l := r) (by simp [U.factors])
  have h : q.divisors.card ≤ 20 := by
    rw [Nat.card_divisors hq.ne',U.factors,prod_pair U.distinct,U.levels.1]
    omega
  have hh : (q.divisors.card:ℝ) ≤ 20 := by exact_mod_cast h
  rw [Pairing.overhead,U.factors,card_pair U.distinct]
  calc
    _ ≤ (2^2*2:ℝ)*20^2 := by gcongr
    _ = _ := by norm_num

theorem split (hg : g ∣ q) : g = p^g.factorization p * r^g.factorization r := by
  let : NeZero q := ⟨(Nat.zero_lt_of_lt U.large).ne'⟩
  have h := Triples.assembled hg
  rw [U.factors,prod_pair U.distinct] at h
  exact h.symm

omit U in
theorem separated_bad {n : ℕ} (hp : p.Prime) (hg : 0 < g)
    (hb : Bad p g) (h : Nat.gcd g n ∣ 2) : n.factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hg' := (hp.dvd_iff_one_le_factorization hg.ne').mpr hb.2.ge
  have ht := (Nat.dvd_prime Nat.prime_two).mp ((Nat.dvd_gcd hg' hd).trans h)
  exact ht.elim hp.ne_one hb.1

theorem patterns {n : ℕ} (hg : g ∣ q) (hn : n ∣ q) (h : Nat.gcd g n ∣ 2)
    (hx : ¬ Good q g) (hy : ¬ Good q n) : (g = p ∧ n = r) ∨ (g = r ∧ n = p) := by
  have hq := Nat.zero_lt_of_lt U.large
  have hg' := Nat.pos_of_dvd_of_pos hg hq
  have hn' := Nat.pos_of_dvd_of_pos hn hq
  have hx' : Bad p g ∨ Bad r g := by
    apply or_iff_not_imp_left.mpr
    simpa [Good,U.factors] using hx
  have hy' : Bad p n ∨ Bad r n := by
    apply or_iff_not_imp_left.mpr
    simpa [Good,U.factors] using hy
  have h' : Nat.gcd n g ∣ 2 := by rwa [Nat.gcd_comm]
  rcases hx' with hx' | hx'
  · have hz := separated_bad U.first hg' hx' h
    rcases hy' with hy' | hy'
    · exact False.elim (zero_ne_one (hz.symm.trans hy'.2))
    have hw := separated_bad U.second hn' hy' h'
    exact Or.inl ⟨by simpa [hx'.2,hw] using U.split hg, by simpa [hy'.2,hz] using U.split hn⟩
  · have hz := separated_bad U.second hg' hx' h
    rcases hy' with hy' | hy'
    · have hw := separated_bad U.first hn' hy' h'
      exact Or.inr ⟨by simpa [hx'.2,hw] using U.split hg, by simpa [hy'.2,hz] using U.split hn⟩
    exact False.elim (zero_ne_one (hz.symm.trans hy'.2))

end Moduli

end BoxMoments.Secants
