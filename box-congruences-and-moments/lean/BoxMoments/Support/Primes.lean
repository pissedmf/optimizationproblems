module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Field.ZMod

/-!
# A prime and a large residue class

The first three lemmas are adapted from the companion modular-hyperbolas
project, file ModularHyperbolas/Collision.lean. Here the ambient dimension
is arbitrary and sites are integral.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Support

open Finset

/-- A finite supply of primes independent of the original modulus. -/
theorem candidate_primes (T : ℕ) (hT : 0 < T) (k : ℕ) :
    ∃ P : Finset ℕ, #P = k ∧ ∀ p ∈ P, p.Prime ∧ T < p ∧ p ≤ 2 ^ k * T := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨P, hc, hp⟩ := ih
    obtain ⟨p, hpr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * T) (by positivity)
    have hne : p ∉ P := fun h => hlt.not_ge (hp p h).2.2
    refine ⟨insert p P, by rw [card_insert_of_notMem hne, hc], ?_⟩
    intro x hx
    rw [pow_succ', mul_assoc]
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hpr, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hlt, hle⟩
    · obtain ⟨h1,h2,h3⟩ := hp x hx
      exact ⟨h1,h2,h3.trans (by omega)⟩

/-- At most `D` large primes can divide a nonzero chart value bounded by `T^D`. -/
theorem bad_primes {T D a : ℕ} (hT : 1 < T) (ha : 0 < a) (hab : a ≤ T ^ D)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ T < p) :
    #(P.filter fun p => p ∣ a) ≤ D := by
  let S := P.filter fun p => p ∣ a
  have hd : ∏ p ∈ S, p ∣ a := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd a)
    apply prod_dvd_prod_of_subset S a.primeFactors id
    intro p h
    obtain ⟨hm, hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hp p hm).1, hd, ha.ne'⟩
  have hle : T ^ #S ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod fun p h => (hp p (mem_filter.mp h).1).2.le
  by_contra! h
  exact (Nat.pow_lt_pow_right hT h).not_ge (hle.trans ((Nat.le_of_dvd ha hd).trans hab))

/-- Some prime keeps at least half the sites on the chosen chart. -/
theorem good_prime {α : Type*} (S : Finset α) (chart : α → ℕ)
    {T D : ℕ} (hT : 1 < T) (ha : ∀ x ∈ S, 0 < chart x ∧ chart x ≤ T ^ D) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ 2 ^ (2 * D + 1) * T ∧
      #S ≤ 2 * #(S.filter fun x => ¬p ∣ chart x) := by
  obtain ⟨P, hc, hp⟩ := candidate_primes T (by omega) (2 * D + 1)
  have hs : (∑ p ∈ P, 2 * #(S.filter fun x => p ∣ chart x)) ≤ ∑ _ ∈ P, #S := by
    rw [← mul_sum]
    simp_rw [card_filter]
    rw [sum_comm]
    have hsum : (∑ x ∈ S, ∑ p ∈ P, if p ∣ chart x then 1 else 0) ≤ ∑ _ ∈ S, D := by
      refine sum_le_sum fun x hx => ?_
      rw [← card_filter]
      exact bad_primes hT (ha x hx).1 (ha x hx).2 P (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
    refine (Nat.mul_le_mul_left _ hsum).trans ?_
    simp only [sum_const, smul_eq_mul, hc]
    nlinarith
  obtain ⟨p, hm, hle⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) hs
  refine ⟨p, (hp p hm).1, (hp p hm).2.1, (hp p hm).2.2, ?_⟩
  have := card_filter_add_card_filter_not (s := S) (fun x => p ∣ chart x)
  omega

variable {ι : Type*} [Fintype ι]

def residue (p : ℕ) (x : ι → ℤ) : ι → ZMod p := fun j => (x j : ZMod p)

/-- The loss is at most twice the number of residue classes. -/
theorem common_class (E : Finset (ι → ℤ)) (a : (ι → ℤ) → ℕ)
    {T D L : ℕ} (hT : 1 < T) (h : ∀ x ∈ E, 0 < a x ∧ a x ≤ T ^ D)
    (hL : 2 * (2 ^ (2 * D + 1) * T) ^ Fintype.card ι * L ≤ E.card) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ 2 ^ (2 * D + 1) * T ∧
      ∃ V ⊆ E, L ≤ V.card ∧ (∀ x ∈ V, ¬ p ∣ a x) ∧
        ∀ x ∈ V, ∀ y ∈ V, residue p x = residue p y := by
  classical
  obtain ⟨p,hp,ht,hu,hm⟩ := good_prime E a hT h
  have : NeZero p := ⟨hp.ne_zero⟩
  let W := E.filter fun x => ¬p ∣ a x
  have hw : #(univ : Finset (ι → ZMod p)) * L ≤ W.card := by
    rw [card_univ,Fintype.card_fun,ZMod.card]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc]
    exact (by gcongr : 2 * p ^ Fintype.card ι * L ≤
      2 * (2 ^ (2 * D + 1) * T) ^ Fintype.card ι * L).trans (hL.trans hm)
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := residue (ι := ι) p) (fun x _ => mem_univ _) univ_nonempty hw
  refine ⟨p,hp,ht,hu,W.filter fun x => residue p x = y,
    (filter_subset _ _).trans (filter_subset _ _),hy,?_,?_⟩
  · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
  · exact fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end BoxMoments.Support
