module

public import BoxMoments.Arithmetic.Conductor
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Choosing translations with many units

For each small prime delete its least populated residue class. For a
larger prime the untranslated offsets already avoid zero. These choices
are compatible by the Chinese remainder theorem. No prime distribution
estimate or random variable is needed.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sharpness

def cost (p : ℕ) : ℝ := p / ((p : ℝ) - 1)

theorem cost_bounds {p : ℕ} (hp : p.Prime) : 1 ≤ cost p ∧ cost p ≤ 2 := by
  have ht : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : 0 < (p : ℝ) - 1 := by linarith
  rw [cost, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith

theorem least_residue {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    ∃ b : ZMod p, (s.filter fun x : ℕ => -(x : ZMod p) = b).card * p ≤ s.card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f := fun x : ℕ => -(x : ZMod p)
  have he : ∑ b : ZMod p, (s.filter fun x => f x = b).card = s.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hsum : ∑ b : ZMod p, (s.filter fun x => f x = b).card * p ≤
      ∑ _ : ZMod p, s.card := by
    rw [← sum_mul, he, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨b, hb⟩

theorem prune {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    ∃ (b : ℕ) (t : Finset ℕ), t ⊆ s ∧ (∀ x ∈ t, ¬p ∣ b + x) ∧
      (s.card : ℝ) ≤ t.card * cost p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, hb⟩ := least_residue hp s
  let f := fun x : ℕ => -(x : ZMod p) = b
  let t := s.filter (fun x => ¬ f x)
  refine ⟨b.val, t, filter_subset _ _, ?_, ?_⟩
  · intro x hx hd
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, ZMod.natCast_zmod_val] at he
    exact (mem_filter.mp hx).2 (eq_neg_of_add_eq_zero_left he).symm
  · have hcount : ((s.filter f).card : ℝ) + t.card = s.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := s) f)
    have hmul : ((s.filter f).card : ℝ) * p ≤ s.card := by exact_mod_cast hb
    have ht : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [cost, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ht)]
    nlinarith only [hmul, congrArg (fun u : ℝ => u * p) hcount]

def product (s : Finset ℕ) (H : ℕ) := ∏ p ∈ s.filter (· ≤ H), cost p

theorem product_one {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (H : ℕ) :
    1 ≤ product s H := one_le_prod₀ fun p hp => (cost_bounds (hs p (mem_filter.mp hp).1)).1

theorem avoid (H : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ (f : ℕ → ℕ) (t : Finset ℕ), t ⊆ Icc 1 H ∧
    (∀ p ∈ s, ∀ x ∈ t, ¬p ∣ f p + x) ∧ (H : ℝ) ≤ t.card * product s H := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, Icc 1 H, Subset.rfl, by simp, ?_⟩
    simp [product, Nat.card_Icc]
  | @insert p s hn ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    obtain ⟨f, t, hsub, hf, ht⟩ := ih hs'
    have hp := hs p (mem_insert_self ..)
    have hstep : ∃ (b : ℕ) (u : Finset ℕ), u ⊆ t ∧ (∀ x ∈ u, ¬p ∣ b + x) ∧
        (t.card : ℝ) ≤ u.card * (if p ≤ H then cost p else 1) := by
      split
      · exact prune hp t
      · rename_i hl
        refine ⟨0, t, Subset.rfl, ?_, by simp⟩
        intro x hx hd
        rw [zero_add] at hd
        have hh := mem_Icc.mp (hsub hx)
        exact hl ((Nat.le_of_dvd hh.1 hd).trans hh.2)
    obtain ⟨b,u,hu,hb,hc⟩ := hstep
    refine ⟨Function.update f p b, u, hu.trans hsub, ?_, ?_⟩
    · intro q hq x hx
      rcases mem_insert.mp hq with rfl | hq
      · rw [Function.update_self]
        exact hb x hx
      · rw [Function.update_of_ne (show q ≠ p from fun e => hn (e ▸ hq))]
        exact hf q hq x (hu hx)
    · have he : product (insert p s) H =
          (if p ≤ H then cost p else 1) * product s H := by
        unfold product
        by_cases h : p ≤ H
        · rw [filter_insert, ite_eq_left h, prod_insert (by simp [hn]), ite_eq_left h]
        · rw [filter_insert, ite_eq_right h, ite_eq_right h, one_mul]
      rw [he, ← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (product_one hs' H)))

theorem translate (q H : ℕ) (hq : q ≠ 0) :
    ∃ a : ℤ, (H : ℝ) ≤ (units q a H).card * product q.primeFactors H := by
  have hs : ∀ p ∈ q.primeFactors, Nat.Prime p := fun _ => Nat.prime_of_mem_primeFactors
  obtain ⟨f,t,ht,hf,hc⟩ := avoid H _ hs
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset f id q.primeFactors
    (fun p hp => (hs p hp).ne_zero) (by
      intro p hp r hr hne
      exact (hs p hp).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs r hr)).mp hd)))
  refine ⟨a, hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
    (zero_le_one.trans (product_one hs H)))⟩
  apply card_le_card_of_injOn (fun x : ℕ => ((a + x : ℕ) : ℤ))
  · intro x hx
    rw [SetLike.mem_coe, mem_units]
    constructor
    · have hh := mem_Icc.mp (ht hx)
      rw [mem_interval]
      dsimp only
      omega
    · rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
      apply Nat.coprime_of_dvd
      intro p hp hd hd'
      have hm := Nat.mem_primeFactors.mpr ⟨hp, hd', hq⟩
      have he : a + x ≡ f p + x [MOD p] := (ha p hm).add_right x
      exact hf p hm x hx ((he.dvd_iff (dvd_refl _)).mp hd)
  · intro x _ y _ he
    exact Nat.add_left_cancel (Int.ofNat_inj.mp he)

end BoxMoments.Sharpness
