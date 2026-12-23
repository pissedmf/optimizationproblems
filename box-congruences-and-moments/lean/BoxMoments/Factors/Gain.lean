module

public import BoxMoments.Factors.Contact

/-!
# Local gain from the escaping blocks

The order left over after the coefficient losses is bounded by the
zeros available in the translated principal divisors of those blocks.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Factors.Marks

open Poles

variable {k F ι α : Type*} [Field k] [Field F] [Algebra k F] {D : Family k F ι}
    [Fintype ι] [DecidableEq ι] {M : Marks D α}

theorem gain (ha : D.initial ∈ D.solutions M.conditions) (p : Fin M.s)
    (A : Finset ι) (x t : ι → F) (hx : ∀ i ∈ A, x i ≠ 0)
    (ht : ∀ i ∈ Aᶜ, t i ≠ 0 ∧ (M.P p).ord (t i) ≤ (M.P p).ord (D.term D.initial i))
    (he : (∏ i ∈ A, x i ^ D.d i) * (∏ i ∈ Aᶜ, t i) ∈ M.conditions) :
    (M.m p:ℤ) ≤ ∑ i ∈ A,
      ((D.d i:ℤ) * (M.P p).ord (x i) - (M.P p).ord (D.term D.initial i)) := by
  have h₁ : ∀ i ∈ A, x i ^ D.d i ≠ 0 := fun i hi => pow_ne_zero _ (hx i hi)
  have h₂ : ∀ i ∈ Aᶜ, t i ≠ 0 := fun i hi => (ht i hi).1
  have h := M.member.mp he p
  have h₃ := (M.P p).prod A (fun i => x i ^ D.d i) h₁
  rw [sum_congr rfl (fun i hi => (M.P p).pow (hx i hi) (D.d i))] at h₃
  have a := prod_ne_zero_iff.mpr h₁
  have b := prod_ne_zero_iff.mpr h₂
  rw [(M.P p).order_mem (mul_ne_zero a b),(M.P p).mul a b,h₃,(M.P p).prod _ _ h₂,
    ← (order_sum ha p).2,← sum_add_sum_compl A (fun i => (M.P p).ord (D.term D.initial i))] at h
  rw [sum_sub_distrib]
  have h₄ := sum_le_sum (s := Aᶜ) fun i hi => (ht i hi).2
  linarith only [h,h₄]

omit [DecidableEq ι] in
theorem charge (ha : D.initial ∈ D.solutions M.conditions) (p : Fin M.s) (x : ι → F)
    (A : Finset ι)
    (h : (M.m p:ℤ) ≤ ∑ i ∈ A,
      ((D.d i:ℤ) * (M.P p).ord (x i) - (M.P p).ord (D.term D.initial i))) :
    M.m p - M.coeffCost p ≤
      ∑ i ∈ A, D.d i * M.C.charge (M.B i) (x i) (M.q p) := by
  have h₁ (i : ι) :
      (D.d i:ℤ) * (M.P p).ord (x i) - (M.P p).ord (D.term D.initial i) ≤
      (D.d i:ℤ) * M.C.charge (M.B i) (x i) (M.q p) + (M.P p).loss (D.P i) := by
    have ht := (M.P p).eval_ge (D.monic i) (M.bounded D.initial i (M.q p))
      ((order_sum ha p).1 i)
    have hc : (M.P p).ord (x i) + (M.B i (M.q p):ℤ) ≤
        M.C.charge (M.B i) (x i) (M.q p) := by
      unfold Curve.charge P
      omega
    unfold Family.term Family.d
    linarith only [ht,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (D.P i).natDegree)]
  have hh := h.trans (sum_le_sum (s := A) fun i _ => h₁ i)
  rw [sum_add_distrib] at hh
  have h₂ : ∑ i ∈ A, (M.P p).loss (D.P i) ≤ M.coeffCost p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sub_le_iff_le_add]
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul]
  exact hh.trans (add_le_add_right (by exact_mod_cast h₂) _)

end BoxMoments.Factors.Marks
