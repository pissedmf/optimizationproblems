module

public import BoxMoments.Dimension.Axes
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# The moving specialization in Example 2.3

Translate both coefficient vectors by the constant 1. On the affine
chart of the projective line the zero divisor condition is divisibility
by a power of the parameter, and a pole bound at infinity is a degree
bound. The first polynomial has degree at most `b+c`, the second is
constant. A whole coordinate subspace lies in the contact locus.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Poles.Example

open Dimension

abbrev Slots (b c : ℕ) := Fin (b+c+1) ⊕ Unit

def high (b c : ℕ) : Fin (c+1) ↪ Slots b c where
  toFun j := Sum.inl ⟨b+j.val,by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Sum.inl.inj h)))

variable {k : Type*} [Field k]

def first (b c : ℕ) (x : Slots b c → k) : k[X] :=
  1 + ∑ i : Fin (b+c+1), C (x (.inl i)) * X^i.val

def second (b c : ℕ) (x : Slots b c → k) : k[X] :=
  C (1 + x (.inr ()))

def contact (k : Type*) [Field k] (b c : ℕ) : Set (Slots b c → k) :=
  {x | (X:k[X])^b ∣ first b c x * second b c x - 1}

theorem budgets (b c : ℕ) (x : Slots b c → k) :
    (first b c x).natDegree ≤ b+c ∧ (second b c x).natDegree = 0 := by
  constructor
  · refine natDegree_add_le _ _ |>.trans (max_le (by simp) ?_)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt)
  · simp [second]

theorem origin (b c : ℕ) : first b c (0 : Slots b c → k) = 1 ∧
    second b c (0 : Slots b c → k) = 1 := by
  simp [first,second]

theorem retained (b c : ℕ) : axes k (univ.map (high b c)) ⊆ contact k b c := by
  intro x hx
  have hy : x (.inr ()) = 0 :=
    hx _ (by simp [high])
  change (X:k[X])^b ∣ first b c x * second b c x - 1
  rw [second,hy,add_zero,map_one,mul_one,first,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i _
  by_cases h : b ≤ i.val
  · exact dvd_mul_of_dvd_right (pow_dvd_pow X h) _
  have he : x (.inl i) = 0 := by
    apply hx
    intro hi
    obtain ⟨j,_,hj⟩ := mem_map.mp hi
    have h' : b+j.val = i.val := congrArg Fin.val (Sum.inl.inj hj)
    omega
  rw [he,map_zero,zero_mul]
  exact dvd_zero _

theorem dimension [Infinite k] (b c : ℕ) :
    ((c+1:ℕ) : ℕ∞) ≤ localDim (contact k b c) 0 := by
  simpa using axes_dimension _ (retained (k := k) b c)

/-- Equality of contact and pole budgets can already occur when `c = 0`. -/
theorem equality (b : ℕ) :
    ((1 + (X:k[X])^b) * 1 - 1) = X^b ∧
    ((1 + (X:k[X])^b) * 1 - 1).natDegree = b := by
  simp

/-- Any fixed smaller multiplier satisfies the weakened strict test
for arbitrarily large contact orders even when the dimension exceeds four. -/
theorem failure (k : Type*) [Field k] [Infinite k] {ρ : ℝ} (hr : ρ < 1)
    {c : ℕ} (hc : 4 < c) (B : ℕ) :
    ∃ b : ℕ, B < b ∧ ρ * ((b:ℝ) + c) < b ∧ 4 < localDim (contact k b c) 0 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (B:ℝ) (ρ * c / (1-ρ)))
  have h := (div_lt_iff₀ (by linarith : 0 < 1-ρ)).mp ((le_max_right _ _).trans_lt hb)
  have hB : (B:ℝ) < b := (le_max_left _ _).trans_lt hb
  refine ⟨b,by exact_mod_cast hB,by linarith,lt_of_lt_of_le ?_ (dimension b c)⟩
  exact_mod_cast (by omega : 4 < c+1)

end BoxMoments.Poles.Example
