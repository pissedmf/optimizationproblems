module

public import BoxMoments.Metrics.Size
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Compatibility with the logarithmic height over ℚ

The elementary gcd formula used for integral boxes agrees exactly
with the adelic height of the corresponding projective coordinates.
-/

@[expose] public section

noncomputable section

open Finset Height

namespace BoxMoments.Birational

variable {J : Type*} [Fintype J]

theorem content (x : J → ℤ) :
    univ.gcd (fun j => (x j).natAbs) = (univ.gcd x).natAbs := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd]
    exact dvd_gcd fun j hj => Int.natCast_dvd.mpr (gcd_dvd hj)
  exact dvd_gcd fun j hj => Int.natAbs_dvd_natAbs.mpr (gcd_dvd hj)

variable [Nonempty J]

theorem max_abs (z : J → ℤ) :
    (⨆ j, |z j|) = ((univ.sup fun j => (z j).natAbs : ℕ) : ℤ) := by
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (z j).natAbs) (mem_univ j))
  obtain ⟨i,hi,h⟩ := univ.exists_max_image (fun j => (z j).natAbs) univ_nonempty
  have he : (univ.sup fun j => (z j).natAbs) = (z i).natAbs :=
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun j => (z j).natAbs) hi)
  rw [he,Int.natCast_natAbs]
  exact Finite.le_ciSup (fun j => |z j|) i

theorem scaled_max (x z : J → ℤ) (c : ℤ) (h : ∀ j, x j = c*z j) :
    (univ.sup fun j => (x j).natAbs) = c.natAbs * (univ.sup fun j => (z j).natAbs) := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rw [h,Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun j => (z j).natAbs) hj)
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun j => (z j).natAbs) univ_nonempty
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sup_le hm)) ?_
  rw [← Int.natAbs_mul,← h]
  exact Finset.le_sup (f := fun j => (x j).natAbs) hi

theorem projective (x : J → ℤ) (hx : ∃ i, x i ≠ 0) :
    logHeight (fun j => (x j : ℚ)) = Metrics.projective x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨z,hz,h₁⟩ := extract_gcd x univ_nonempty
  let c := univ.gcd x
  have he (j) : x j = c*z j := hz j (mem_univ _)
  have hn : c ≠ 0 := left_ne_zero_of_mul (by rw [← he i]; exact hi)
  have hn' : z i ≠ 0 := right_ne_zero_of_mul (by rw [← he i]; exact hi)
  have hm : 1 ≤ univ.sup (fun j => (z j).natAbs) :=
    (Int.natAbs_pos.mpr hn').trans_le (Finset.le_sup (f := fun j => (z j).natAbs) (mem_univ i))
  have hq : (fun j => (x j:ℚ)) = (c:ℚ) • (Int.cast ∘ z) := by
    funext j
    rw [he,Int.cast_mul]
    rfl
  rw [hq,logHeight_smul_eq_logHeight _ (Int.cast_ne_zero.mpr hn),
    Rat.logHeight_eq_max_abs_of_gcd_eq_one h₁,max_abs,Int.cast_natCast,Metrics.projective,
    content,scaled_max x z c he,Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr hn),
    max_eq_right (Nat.one_le_cast.mpr hm)]

theorem coordinate (x : ℤ) : logHeight₁ (x:ℚ) = Geometry.hInt x := by
  rw [Rat.logHeight₁_eq_log_max]
  simp [Geometry.hInt,max_comm]

end BoxMoments.Birational
