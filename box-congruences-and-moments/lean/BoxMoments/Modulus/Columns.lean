module

public import BoxMoments.Modulus.Elimination

/-!
# A uniform bound for the integral elimination

No count of the rows occurs in the bound. The rows can form an
arbitrary set as long as their entries are bounded.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

variable {κ : Type*} [Fintype κ] {q : ℤ} {u : Row κ} {B : ℕ}

def Kills (A : Set (Row κ)) (R : κ → Row κ) := ∀ a ∈ A, ∀ j, a ⬝ᵥ R j = 0

structure Result (A : Set (Row κ)) (q : ℤ) (u : Row κ) (M : ℕ) (d : ℤ)
    (y : Row κ) (R : κ → Row κ) : Prop where
  kill : Kills A R
  conserve : Preserves q u d y R
  ne : d ≠ 0
  size : d.natAbs ≤ M
  small : ∀ j, Small M (R j)

theorem eliminate (A : Set (Row κ)) (ha : ∀ a ∈ A, q ∣ a ⬝ᵥ u)
    (hb : ∀ a ∈ A, Small B a) (k : ℕ) (s : Finset κ) (hs : s.card ≤ k)
    (C : ℕ) (hc : 1 ≤ C) (hl : 2 * (Fintype.card κ * B) ≤ C)
    (d : ℤ) (y : Row κ) (R : κ → Row κ) (he : Preserves q u d y R)
    (hd : d ≠ 0) (hd' : d.natAbs ≤ C) (hR : ∀ j, Small C (R j))
    (hz : ∀ j ∉ s, R j = 0) :
    ∃ e z W, Result A q u (C ^ (3^k)) e z W := by
  classical
  induction k generalizing s C d y R with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (by omega)
    refine ⟨d,y,R,?_,he,hd,by simpa using hd',by simpa using hR⟩
    intro a _ j
    rw [hz j (by simp [this]),dotProduct_zero]
  | succ k ih =>
    by_cases hk : Kills A R
    · have hu : C ≤ C ^ (3^(k+1)) := Nat.le_self_pow (by positivity) _
      exact ⟨d,y,R,hk,he,hd,hd'.trans hu,fun j i => (hR j i).trans hu⟩
    unfold Kills at hk
    push Not at hk
    obtain ⟨a,hm,j,hj⟩ := hk
    have hj' : j ∈ s := by
      by_contra hn
      exact hj (by rw [hz j hn,dotProduct_zero])
    have hs' : (s.erase j).card ≤ k := by rw [card_erase_of_mem hj']; omega
    obtain ⟨z,hz'⟩ := he.pivot_step j (ha a hm)
    have hw : ∀ l ∉ s.erase j, pivot R a j l = 0 := by
      intro l h
      by_cases hlj : l = j
      · subst l
        exact pivot_zero ..
      exact pivot_empty _ _ (hz l (fun hy => h (mem_erase.mpr ⟨hlj,hy⟩)))
    have hp : 2 * (Fintype.card κ * B) * C ^ 2 ≤ C ^ 3 :=
      (Nat.mul_le_mul_right _ hl).trans (le_of_eq (by ring))
    have hi : ∀ l, Small (C^3) (pivot R a j l) :=
      fun l i => (pivot_bound (hb a hm) hR j l i).trans hp
    have hl' : C ≤ C ^ 3 := Nat.le_self_pow (by decide) _
    have hu : ((a ⬝ᵥ R j) * d).natAbs ≤ C^3 := by
      rw [Int.natAbs_mul]
      refine (Nat.mul_le_mul (dot_bound (hb a hm) (hR j)) hd').trans ?_
      apply le_trans _ hp
      rw [mul_assoc (Fintype.card κ * B),← sq]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    rw [pow_succ',pow_mul]
    exact ih _ hs' _ (hc.trans hl') (hl.trans hl') _ z _ hz' (mul_ne_zero hj hd) hu hi hw

theorem columns (A : Set (Row κ)) (ha : ∀ a ∈ A, q ∣ a ⬝ᵥ u)
    (hb : ∀ a ∈ A, Small B a) (C : ℕ) (hc : 1 ≤ C)
    (hl : 2 * (Fintype.card κ * B) ≤ C) :
    ∃ d y R, Result A q u (C ^ (3 ^ Fintype.card κ)) d y R := by
  classical
  refine eliminate A ha hb _ univ (card_univ.le) C hc hl 1 0 (fun j => Pi.single j 1)
    ?_ one_ne_zero hc ?_ (by simp)
  · intro w
    simp only [test,dotProduct_single,mul_one,dotProduct_zero,mul_zero,zero_add,one_mul]
    exact dotProduct_comm _ _
  · intro j i
    by_cases h : i = j
    · simpa [h] using hc
    simp [Pi.single_eq_of_ne h]

end BoxMoments.Modulus
