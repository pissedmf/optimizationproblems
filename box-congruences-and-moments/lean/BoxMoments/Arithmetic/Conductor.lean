module

public import BoxMoments.Analysis.Collisions
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Int.Interval

/-!
# Conductors and unit intervals

A conductor is the additive order of a residue. Only elements with an
explicit unit hypothesis are cancelled in the ring of residues.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {q r : ℕ} [NeZero q]

/-- A shifted interval with its left endpoint excluded. -/
def interval (a : ℤ) (H : ℕ) := Ico (a + 1) (a + 1 + (H : ℤ))

@[simp] theorem mem_interval {a x : ℤ} {H : ℕ} :
    x ∈ interval a H ↔ a < x ∧ x ≤ a + H := by
  rw [interval, mem_Ico]
  omega

@[simp] theorem card_interval (a : ℤ) (H : ℕ) : (interval a H).card = H := by
  simp [interval, Int.card_Ico]

/-- Units in the original interval, before any reduction of modulus. -/
def units (q : ℕ) (a : ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (interval a H).filter (fun x => IsUnit (x : ZMod q))

omit [NeZero q] in
@[simp] theorem mem_units {a x : ℤ} {H : ℕ} :
    x ∈ units q a H ↔ x ∈ interval a H ∧ IsUnit (x : ZMod q) := by
  classical
  exact mem_filter

theorem units_subset (a : ℤ) (H q : ℕ) : units q a H ⊆ interval a H :=
  fun _ hx => (mem_units.mp hx).1

theorem conductor (c : ZMod q) : addOrderOf c = q / Nat.gcd q c.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe c.val (NeZero.ne q)

theorem conductor_dvd (c : ZMod q) : addOrderOf c ∣ q := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := c))

omit [NeZero q] in
theorem unit_inverse {u : ZMod q} (hu : IsUnit u) : IsUnit u⁻¹ :=
  IsUnit.of_mul_eq_one u (ZMod.inv_mul_of_unit _ hu)

omit [NeZero q] in
theorem conductor_mul_unit (c : ZMod q) {u : ZMod q} (hu : IsUnit u) :
    addOrderOf (c * u) = addOrderOf c := by
  apply Nat.dvd_antisymm <;> rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  · rw [← smul_mul_assoc, addOrderOf_nsmul_eq_zero, zero_mul]
  · apply hu.mul_right_cancel
    rw [smul_mul_assoc, addOrderOf_nsmul_eq_zero, zero_mul]

omit [NeZero q] in
theorem conductor_unit {u : ZMod q} (hu : IsUnit u) : addOrderOf u = q := by
  simpa [ZMod.addOrderOf_one] using conductor_mul_unit 1 hu

/-- The reciprocal phase at an integer input. -/
def reciprocal (c : ZMod q) (x : ℤ) := c * (x : ZMod q)⁻¹

omit [NeZero q] in
theorem reciprocal_order (c : ZMod q) {x : ℤ} (hx : IsUnit (x : ZMod q)) :
    addOrderOf (reciprocal c x) = addOrderOf c :=
  conductor_mul_unit _ (unit_inverse hx)

omit [NeZero q] in
theorem reciprocal_eq_iff (c : ZMod q) {x y : ℤ}
    (hx : IsUnit (x : ZMod q)) (hy : IsUnit (y : ZMod q)) :
    reciprocal c x = reciprocal c y ↔ (addOrderOf c : ℤ) ∣ y - x := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul, Int.cast_sub, sub_mul, sub_eq_zero]
  have h : ∀ (x y : ℤ), IsUnit (x : ZMod q) →
      reciprocal c x * ((x : ZMod q) * y) = (y : ZMod q) * c := by
    intro x y h
    rw [reciprocal, ← mul_assoc, mul_assoc c, ZMod.inv_mul_of_unit _ h, mul_one, mul_comm]
  rw [← h x y hx, ← h y x hy, mul_comm (y : ZMod q) (x : ZMod q)]
  exact ⟨fun e => congrArg (· * _) e, (hx.mul hy).mul_right_cancel⟩

omit [NeZero q] in
theorem reduce_reciprocal (hr : r ∣ q) (c : ZMod q) {x : ℤ}
    (hx : IsUnit (x : ZMod q)) :
    ZMod.castHom hr (ZMod r) (reciprocal c x) =
      reciprocal (ZMod.castHom hr (ZMod r) c) x := by
  rw [reciprocal, reciprocal, map_mul]
  congr 1
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_intCast, map_one] using
    congrArg (ZMod.castHom hr (ZMod r)) (ZMod.mul_inv_of_unit _ hx)

/-- Two entries in the same width-m block have distance strictly below m. -/
theorem block_injective {m H : ℕ} {a x y : ℤ} (hm : 0 < m)
    (hx : x ∈ interval a H) (hy : y ∈ interval a H)
    (he : (x - a - 1).toNat / m = (y - a - 1).toNat / m)
    (hd : (m : ℤ) ∣ y - x) : x = y := by
  rw [mem_interval] at hx hy
  have h1 := Nat.mod_add_div (x - a - 1).toNat m
  have h2 := Nat.mod_add_div (y - a - 1).toNat m
  rw [he] at h1
  have hx' := Nat.mod_lt (x - a - 1).toNat hm
  have hy' := Nat.mod_lt (y - a - 1).toNat hm
  have hh : (y - x).natAbs < (m : ℤ).natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hh
  omega

theorem one_fibre {s : Finset ℤ} {a : ℤ} {H : ℕ} (hs : s ⊆ units q a H)
    (c t : ZMod q) :
    (fibre s (reciprocal c) t).card ≤ H ⌈/⌉ addOrderOf c := by
  have hm := addOrderOf_pos c
  rw [← card_range (H ⌈/⌉ addOrderOf c)]
  refine card_le_card_of_injOn (fun x => (x - a - 1).toNat / addOrderOf c) ?_ ?_
  · intro x hx
    have h := mem_interval.mp (mem_units.mp (hs (mem_filter.mp hx).1)).1
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hm, mul_comm]
    exact lt_of_lt_of_le (show (x - a - 1).toNat < H by omega)
      ((ceilDiv_le_iff_le_mul hm).mp le_rfl)
  · intro x hx y hy he
    rcases mem_filter.mp hx with ⟨hx, ex⟩
    rcases mem_filter.mp hy with ⟨hy, ey⟩
    rcases mem_units.mp (hs hx) with ⟨hx, hux⟩
    rcases mem_units.mp (hs hy) with ⟨hy, huy⟩
    exact block_injective hm hx hy he ((reciprocal_eq_iff c hux huy).mp (ex.trans ey.symm))

/-- Sharp one-list upper bound for an arbitrary subset of the unit interval. -/
theorem one_list {s : Finset ℤ} {a : ℤ} {H : ℕ} (hs : s ⊆ units q a H)
    (c : ZMod q) (w : ℤ → ℂ) :
    meanSq (wave s (reciprocal c) w) ≤ ((H ⌈/⌉ addOrderOf c : ℕ) : ℝ) * mass s w :=
  wave_bound _ _ _ (fun t => by exact_mod_cast one_fibre hs c t)

theorem reduce_mixed {ι : Type*} [Fintype ι] [DecidableEq ι] [NeZero r] (hr : r ∣ q)
    (s : ι → Finset ℤ) (c : ι → ZMod q) (w : ι → ℤ → ℂ)
    (hs : ∀ i, ∀ x ∈ s i, IsUnit (x : ZMod q)) :
    mixed s (fun i => reciprocal (c i)) w ≤
      mixed s (fun i => reciprocal (ZMod.castHom hr (ZMod r) (c i))) (fun i => absolute (w i)) := by
  have h : ∀ x ∈ box s, ZMod.castHom hr (ZMod r) (total (fun i => reciprocal (c i)) x) =
      total (fun i => reciprocal (ZMod.castHom hr (ZMod r) (c i))) x := by
    intro x hx
    rw [total, total, map_sum]
    exact sum_congr rfl fun i _ => reduce_reciprocal _ _ (hs i _ (mem_box.mp hx i))
  refine mixed_reduction _ _ _ _ fun x hx y hy he => ?_
  rw [← h x hx, ← h y hy, he]

end BoxMoments
