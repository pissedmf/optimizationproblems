module

public import BoxMoments.Cluster.Filtration

/-!
# Normalizing the jet controls the whole series

Suppose all displacement coefficients have order at least -g, and
one of the first K has order exactly -g. Normalize just this finite
table. The scale has order at least g/K, which suffices to discard
every higher coefficient.
-/

@[expose] public section

noncomputable section

open PowerSeries

namespace BoxMoments.Cluster

open Witness

structure Gauge (L : Type*) [Field L] extends Orders L where
  ring : ValuationSubring L
  integral : ∀ x, high x 0 ↔ x ∈ ring
  root : ∀ x (n : ℕ) (r : ℝ), 0 < n → high (x^n) (n*r) → high x r
  strict : ∀ r, 0 < r → ¬high 1 r

variable {ι L : Type*} [Field L] {D : Gauge L} {K : ℕ} {g : ℝ}

def entry (u : ι → PowerSeries L) (s : ι × Fin K) :=
  coeff (s.2.val + 1) (u s.1)

/-- The attainment condition includes an inverse of the prescribed order. -/
structure Jet (D : Gauge L) (K : ℕ) (u : ι → PowerSeries L) (g : ℝ) : Prop where
  positive : 0 < g
  vanishes : ∀ i, coeff 0 (u i) = 0
  lower : ∀ i h, D.high (coeff h (u i)) (-g)
  attained : ∃ (j : Index ι K) (v : L), D.high v g ∧ v * entry u j = 1

variable [Fintype ι] [IsAlgClosed L] {u : ι → PowerSeries L}

theorem Jet.normalize (h : Jet D K u g) :
    ∃ t : L, D.high t (g/K) ∧
      (∀ s : Index ι K, D.high (entry u s * t ^ (s.2.val+1)) 0) ∧
      ∃ s : Index ι K, entry u s * t ^ (s.2.val+1) = 1 := by
  obtain ⟨j,v,hv,he⟩ := h.attained
  obtain ⟨t,ht,hj⟩ := Systems.scale D.ring (entry u : Index ι K → L)
    ⟨j,right_ne_zero_of_mul_eq_one he⟩
  have hi (s) := (D.integral _).mpr (ht s)
  refine ⟨t,?_,hi,hj⟩
  have hm := D.mul hv (hi j)
  rw [← mul_assoc,he,one_mul,add_zero] at hm
  apply D.root _ (j.2.val+1) _ (Nat.succ_pos _)
  have hK := Nat.zero_lt_of_lt j.2.isLt
  have hl : (↑(j.2.val+1) : ℝ) ≤ K := by exact_mod_cast j.2.isLt
  apply D.lower hm
  exact (mul_le_mul_of_nonneg_right hl (div_nonneg h.positive.le (Nat.cast_nonneg K))).trans
    (le_of_eq (mul_div_cancel₀ _ (Nat.cast_pos.mpr hK).ne'))

omit [Fintype ι] [IsAlgClosed L] in
theorem Jet.tail (h : Jet D K u g) {t : L} (ht : D.high t (g/K)) (i : ι) {n : ℕ}
    (hn : K < n) : D.high (coeff n (rescale t (u i))) (g/K) := by
  rw [coeff_rescale]
  apply D.lower (D.mul (D.toOrders.pow n ht) (h.lower i n))
  obtain ⟨j,_⟩ := h.attained
  have hK := Nat.zero_lt_of_lt j.2.isLt
  have hm : (K : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hl := mul_le_mul_of_nonneg_right hm (div_nonneg h.positive.le (Nat.cast_nonneg K))
  rw [add_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr hK).ne',one_mul] at hl
  linarith

end BoxMoments.Cluster
