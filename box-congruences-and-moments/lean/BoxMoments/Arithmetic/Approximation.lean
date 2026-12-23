module

public import BoxMoments.Arithmetic.Conductor

/-!
# Simultaneous dilation and small signed representatives

A finite pigeonhole argument proves (7.2) using integer residue
representatives. The record of each entry is ternary, and distinguishes
a failed multiplier from both possible readings.
-/

@[expose] public section

namespace BoxMoments.Orientation

open Finset

variable {ι : Type*} {q B : ℕ} [NeZero q]

def read (σ : Bool) (x : ZMod q) := if σ then -x else x

def Small (B : ℕ) (x : ZMod q) : Prop := 0 < x.val ∧ x.val * B < q

instance (B : ℕ) (x : ZMod q) : Decidable (Small B x) := by unfold Small; infer_instance

def mark (B : ℕ) (x : ZMod q) : Option Bool :=
  if Small B x then some false else if Small B (-x) then some true else none

omit [NeZero q] in
theorem small_of_mark {x : ZMod q} {σ : Bool} (h : mark B x = some σ) :
    Small B (read σ x) := by
  unfold mark at h
  split_ifs at h with hp hn
  · cases h
    exact hp
  · cases h
    exact hn

omit [NeZero q] in
theorem mark_success {x : ZMod q} (h : Small B x ∨ Small B (-x)) :
    ∃ σ, mark B x = some σ := by
  by_cases hp : Small B x
  · exact ⟨false, ite_eq_left hp⟩
  exact ⟨true, by rw [mark, ite_eq_right hp, ite_eq_left (h.resolve_left hp)]⟩

def bucket (B : ℕ) (x : ZMod q) := x.val * B / q

theorem bucket_lt (hB : 0 < B) (x : ZMod q) : bucket B x < B := by
  rw [bucket, Nat.div_lt_iff_lt_mul (NeZero.pos q), mul_comm B]
  exact Nat.mul_lt_mul_of_pos_right x.val_lt hB

theorem close {x y : ZMod q} (he : bucket B x = bucket B y) (hle : y.val ≤ x.val) :
    (x - y).val * B < q := by
  unfold bucket at he
  have hx := Nat.mod_add_div (x.val * B) q
  have hy := Nat.mod_add_div (y.val * B) q
  rw [he] at hx
  have ht := Nat.mod_lt (x.val * B) (NeZero.pos q)
  rw [ZMod.val_sub hle, Nat.sub_mul]
  omega

theorem small_difference {x y : ZMod q} (he : bucket B x = bucket B y) (hne : x - y ≠ 0) :
    Small B (x - y) ∨ Small B (-(x - y)) := by
  rcases le_total y.val x.val with h | h
  · exact Or.inl ⟨Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hne), close he h⟩
  · have hn := neg_ne_zero.mpr hne
    rw [neg_sub] at hn ⊢
    exact Or.inr ⟨Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hn), close he.symm h⟩

/-- A pair of multiples in the same cube. -/
theorem same_cube [Fintype ι] (hB : 0 < B) (x : ι → ZMod q) :
    ∃ a b : ℕ, b < a ∧ a ≤ B ^ Fintype.card ι ∧
      ∀ i, bucket B (a • x i) = bucket B (b • x i) := by
  classical
  let f (k : Fin (B ^ Fintype.card ι + 1)) (i : ι) : Fin B :=
    ⟨bucket B (k.val • x i), bucket_lt hB _⟩
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp)
  have hn : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨b.val, a.val, h, Nat.le_of_lt_succ b.isLt,
      fun i => congrArg Fin.val (congrFun he.symm i)⟩
  · exact ⟨a.val, b.val, h, Nat.le_of_lt_succ a.isLt,
      fun i => congrArg Fin.val (congrFun he i)⟩

/-- One multiplier works simultaneously for all entries of high order. -/
theorem simultaneous [Fintype ι] (hB : 0 < B) (x : ι → ZMod q) :
    ∃ k : Fin (B ^ Fintype.card ι + 1), 0 < k.val ∧
      ∀ i, B ^ Fintype.card ι < addOrderOf (x i) → ∃ σ, mark B (k.val • x i) = some σ := by
  obtain ⟨a, b, hlt, ha, he⟩ := same_cube hB x
  let k : Fin (B ^ Fintype.card ι + 1) := ⟨a - b, by omega⟩
  have hk : 0 < k.val := Nat.sub_pos_of_lt hlt
  refine ⟨k, hk, fun i hi => mark_success ?_⟩
  have hn : k.val • x i ≠ 0 := by
    intro hz
    have h := Nat.le_of_dvd hk (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
    exact (Nat.not_le_of_lt hi) (h.trans (Nat.le_of_lt_succ k.isLt))
  have heq : k.val • x i = a • x i - b • x i := by
    change (a - b) • x i = _
    simp only [nsmul_eq_mul, Nat.cast_sub hlt.le, sub_mul]
  rw [heq] at hn ⊢
  exact small_difference (he i) hn

/-- Even an arbitrary nonempty subcollection of small positives avoids zero. -/
theorem small_sum (J : Finset ι) (hJ : J.Nonempty) (hB : J.card ≤ B) (y : ι → ZMod q)
    (hy : ∀ i ∈ J, Small B (y i)) : (∑ i ∈ J, y i) ≠ 0 := by
  have ht : (∑ i ∈ J, (y i).val) * B < q * B := by
    rw [sum_mul]
    have h := sum_lt_sum_of_nonempty hJ (fun i hi => (hy i hi).2)
    rw [sum_const, smul_eq_mul, mul_comm] at h
    exact h.trans_le (Nat.mul_le_mul_left _ hB)
  have hl := Nat.lt_of_mul_lt_mul_right ht
  have hp := sum_pos (fun i hi => (hy i hi).1) hJ
  intro he
  have hn : ((∑ i ∈ J, (y i).val : ℕ) : ZMod q) = 0 := by simpa using he
  exact (Nat.not_le_of_lt hl) (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp hn))

end BoxMoments.Orientation
