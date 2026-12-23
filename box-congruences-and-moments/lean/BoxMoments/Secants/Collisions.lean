module

public import BoxMoments.Secants.SixthProfile

/-!
# The two unconditional collision estimates

The statement includes the reversed signs. The input weights can
be complex, and the collision sum is taken with absolute values.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {q p r H K l m : ℕ} [NeZero q] {c d : ZMod q} {B : ℝ}

def Bound (H K : ℕ) (c d : ZMod q) (l m : ℕ) (B : ℝ) :=
  ∀ a b : ℤ, ∀ s ⊆ units q a H, ∀ t ⊆ units q b K, ∀ w v : ℤ → ℂ,
    cross (cell (reciprocal c) (reciprocal d) s t l m) (pairWeight w v) (pairWeight w v) ≤
      B * (mass s w * mass t v)

theorem orient (hc : IsUnit c) (hd : IsUnit d)
    (h : ∀ d' : ZMod q, IsUnit d' → ∀ a b : ℤ,
      EstimateAt (units q a H) (units q b K) c d' l m B) :
    Bound H K c d l m (B^2) ∧ Bound H K c d m l (B^2) := by
  have hf := full hc hd
  constructor
  · intro a b s hs t ht w v
    rcases (cell (reciprocal c) (reciprocal d) s t l m).eq_empty_or_nonempty with he | he
    · rw [he,cross,sum_empty]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    exact (h d hd a b).cell_le hf hs ht (fun _ hx => (mem_units.mp (hs hx)).2)
      (fun _ hy => (mem_units.mp (ht hy)).2) he w v
  · intro a b s hs t ht w v
    rcases (cell (reciprocal c) (reciprocal d) s t m l).eq_empty_or_nonempty with he | he
    · rw [he,cross,sum_empty]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    exact (h (-d) hd.neg a b).flip_le hf hs ht (fun _ hx => (mem_units.mp (hs hx)).2)
      (fun _ hy => (mem_units.mp (ht hy)).2) he w v

theorem small (hp : p.Prime) (hr : r.Prime) (hn : p ≠ r) (hq : Small p r q)
    (hc : IsUnit c) (hd : IsUnit d) (hv : H*K ≤ q) :
    Bound H K c d r p 4 ∧ Bound H K c d p r 4 := by
  rw [show (4:ℝ) = 2^2 by norm_num]
  exact orient hc hd fun _ hd' => small_estimate hp hr hn hq hc hd' hv

theorem sixth (U : Sixth p r q) (hc : IsUnit c) (hd : IsUnit d) (hv : H*K ≤ q) :
    Bound H K c d (p^2) (r^2) ((√2+4)^2) ∧ Bound H K c d (r^2) (p^2) ((√2+4)^2) :=
  orient hc hd fun _ hd' => sixth_estimate U hc hd' hv

end BoxMoments.Secants
