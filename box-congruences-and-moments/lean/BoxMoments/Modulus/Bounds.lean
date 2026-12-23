module

public import BoxMoments.Modulus.Orders
public import BoxMoments.Counting.Translation

/-!
# Bounds for the coefficient rows of translated boxes
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H d : ι → ℕ} {x : ι → ℤ}

def boxSize (H : ι → ℕ) := ∏ i, H i

omit [DecidableEq ι] in
theorem boxSize_cast (H : ι → ℕ) : (boxSize H : ℝ) = volume H := by
  simp [boxSize,volume,vol,sides]

omit [DecidableEq ι] in
theorem boxSize_pos (hH : ∀ i, 0 < H i) : 0 < boxSize H :=
  prod_pos fun i _ => hH i

omit [DecidableEq ι] in
theorem side_le_size (hH : ∀ i, 0 < H i) (i : ι) : H i ≤ boxSize H :=
  single_le_prod (fun j _ => hH j) (mem_univ i)

theorem translated_abs (hH : ∀ i, 0 < H i) (hx : x ∈ sites 0 H) (i : ι) :
    (x i).natAbs ≤ boxSize H := by
  apply le_trans _ (side_le_size hH i)
  have hh := mem_interval.mp (mem_sites.mp hx i)
  simp only [Pi.zero_apply,zero_add] at hh
  omega

namespace Modulus

def row (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ) : Row (Grid.rect d) :=
  fun e => ∏ i, Grid.factor d J x i (e.val i)

theorem factor_bound (hH : ∀ i, 0 < H i) (hx : x ∈ sites 0 H) (J : Finset ι)
    (i : ι) {k : ℕ} (hk : k ≤ d i) :
    (Grid.factor d J x i k).natAbs ≤ boxSize H ^ d i := by
  by_cases h : i ∈ J
  · rw [Grid.factor,ite_eq_left h]
    split
    · simpa using Nat.one_le_pow (d i) _ (boxSize_pos hH)
    simp
  rw [Grid.factor,ite_eq_right h,Int.natAbs_pow]
  exact (Nat.pow_le_pow_left (translated_abs hH hx i) _).trans (Nat.pow_le_pow_right (boxSize_pos hH) hk)

theorem row_bound (d : ι → ℕ) (hH : ∀ i, 0 < H i) (hx : x ∈ sites 0 H)
    (J : Finset ι) (k : ℕ) :
    Small (boxSize H ^ ((∑ i, d i) + k)) (row d J x) := by
  intro e
  have hh : (row d J x e).natAbs = ∏ i, (Grid.factor d J x i (e.val i)).natAbs := by
    let f : ℤ →* ℕ := ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩
    exact map_prod f _ _
  rw [hh]
  refine le_trans ?_ (Nat.pow_le_pow_right (boxSize_pos hH) (Nat.le_add_right _ k))
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => factor_bound hH hx J i (Grid.mem_rect.mp e.property i)

omit [DecidableEq ι] in
theorem budget_bound (d : ι → ℕ) (hH : ∀ i, 0 < H i) (J : Finset ι)
    {k : ℕ} {γ : ℝ} (hg : γ ≤ k) :
    volume H ^ γ * budget d (sides H) J ≤
      ((boxSize H ^ ((∑ i, d i) + k) : ℕ) : ℝ) := by
  have hp := volume_ge_one hH
  have h₁ : budget d (sides H) J ≤ volume H ^ (∑ i, d i) := by
    rw [← prod_pow_eq_pow_sum]
    refine (budget_le (L := sides H) (U := fun _ => volume H) (fun _ => Nat.cast_nonneg _)
      (fun i => ?_) d J).trans ?_
    · rw [← boxSize_cast]
      exact Nat.cast_le.mpr (side_le_size hH i)
    · exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ =>
        pow_nonneg (zero_le_one.trans hp) _) (fun _ _ _ => one_le_pow₀ hp)
  have hh := Real.rpow_le_rpow_of_exponent_le hp hg
  rw [Real.rpow_natCast] at hh
  rw [Nat.cast_pow,boxSize_cast,pow_add,mul_comm]
  exact mul_le_mul h₁ hh (by positivity) (by positivity)

end Modulus

end BoxMoments
