module

public import BoxMoments.Cluster.Identity
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The multiplicity budget

A polynomial of degree at most twice the contact multiplicity cannot
have high multiplicity at every point of the chosen cluster. The count
uses multiplicity in the residue field and works in any characteristic.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Cluster

variable {L : Type*} [Field L] {r m K : ℕ}

theorem total_order {P : L[X]} (hp : P ≠ 0) {z : Fin r → L} (hz : Function.Injective z)
    (hr : ∀ i, P.IsRoot (z i)) : ∑ i, rootMultiplicity (z i) P ≤ P.natDegree := by
  classical
  have ht : univ.image z ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr i))
  apply le_trans _ (card_roots' P)
  rw [← Multiset.toFinset_sum_count_eq]
  simp_rw [count_roots]
  rw [← sum_image (f := fun a => rootMultiplicity a P) hz.injOn]
  exact sum_le_sum_of_subset ht

def rate (K : ℕ) : ℝ := 3 / K
def count (K m : ℕ) := ⌈rate K * m⌉₊

theorem rate_pos (hk : 0 < K) : 0 < rate K := by unfold rate; positivity

theorem choose_root (hk : 0 < K) (hm : 0 < m) {P : L[X]} (hp : P ≠ 0)
    (hd : P.natDegree ≤ 2*m) {z : Fin (count K m) → L} (hz : Function.Injective z)
    (hr : ∀ i, P.IsRoot (z i)) : ∃ i, 0 < rootMultiplicity (z i) P ∧ rootMultiplicity (z i) P ≤ K := by
  by_contra! h
  have hh (i) := h i ((rootMultiplicity_pos hp).mpr (hr i))
  have hw : count K m * K ≤ 2*m := by
    have hl := sum_le_sum (s := univ) fun i _ => (hh i).le
    simpa using (hl.trans (total_order hp hz hr)).trans hd
  have hw' : (count K m : ℝ) * K ≤ 2*m := by exact_mod_cast hw
  have hle : 3 * (m : ℝ) ≤ (count K m : ℝ) * K := by
    rw [← div_le_iff₀ (Nat.cast_pos.mpr hk),mul_div_right_comm]
    exact Nat.le_ceil _
  linarith [(Nat.cast_pos.mpr hm : 0 < (m : ℝ))]

theorem cost {n : ℕ} (m : Fin n → ℕ) (hk : 0 < K) :
    (∑ p, (count K (m p) : ℝ)) ≤ rate K * (∑ p, (m p : ℝ)) + n := by
  have ht := sum_le_sum (s := univ) fun p _ =>
    (Nat.ceil_lt_add_one (mul_nonneg (rate_pos hk).le (Nat.cast_nonneg (m p)))).le
  simpa only [count,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] using ht

end BoxMoments.Cluster
