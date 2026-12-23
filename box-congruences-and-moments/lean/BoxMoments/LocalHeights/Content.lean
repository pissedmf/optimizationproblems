module

public import BoxMoments.Sections.Places

/-!
# Content and the largest local norm in Lemma 4.2

The most precise component of the ideal is detected by a generator
of largest absolute value. Some generators may vanish.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Metrics Sections

variable {ι : Type*} [Fintype ι] {p : ℕ}

def gcd (f : ι → ℤ) := univ.gcd fun j => (f j).natAbs

theorem order (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    (x.natAbs.factorization p : ℝ) * Real.log p = -Real.log (size p x) := by
  simpa only [Sections.integer,Finsupp.onFinset_apply] using finite_integer hp hx

theorem min_order (hp : p.Prime) {f : ι → ℤ} {i : ι}
    (hi : 0 < size p (f i)) (h : ∀ j, size p (f j) ≤ size p (f i)) :
    (gcd f).factorization p = (f i).natAbs.factorization p := by
  have hn : ∀ j, f j = 0 → size p (f j) = 0 :=
    fun j hj => by simp [hj,size]
  have hfi : 0 < (f i).natAbs := Int.natAbs_pos.mpr (fun he => hi.ne' (hn i he))
  have hd : gcd f ∣ (f i).natAbs := Finset.gcd_dvd (mem_univ i)
  have hg := (Nat.pos_of_dvd_of_pos hd hfi).ne'
  apply le_antisymm (((Nat.factorization_le_iff_dvd hg hfi.ne').mpr hd) p)
  rw [← hp.pow_dvd_iff_le_factorization hg]
  apply Finset.dvd_gcd
  intro j _
  by_cases hj : f j = 0
  · simp [hj]
  have hjp : 0 < size p (f j) := by
    let : Fact p.Prime := ⟨hp⟩
    exact Rat.cast_pos.mpr ((padicNorm.nonneg _).lt_of_ne
      (padicNorm.ne_zero (Int.cast_ne_zero.mpr hj)).symm)
  have hl := Real.log_le_log hjp (h j)
  have hm : ((f i).natAbs.factorization p:ℝ) * Real.log p ≤
      ((f j).natAbs.factorization p:ℝ) * Real.log p := by
    rw [order hp (Int.natAbs_pos.mp hfi),order hp hj]
    exact neg_le_neg hl
  exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr hj).ne').mpr
    (Nat.cast_le.mp (le_of_mul_le_mul_right hm (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt))))

theorem largest (hp : p.Prime) {f : ι → ℤ} {i : ι}
    (hi : 0 < size p (f i)) (h : ∀ j, size p (f j) ≤ size p (f i)) :
    ((gcd f).factorization p : ℝ) * Real.log p = -Real.log (size p (f i)) := by
  rw [min_order hp hi h]
  apply order hp
  intro he
  simp [he,size] at hi

def extend (f : ι → ℤ) (z : ℤ) : Option ι → ℤ
  | none => z
  | some j => f j

theorem gcd_extend (f : ι → ℤ) (z : ℤ) :
    gcd (extend f z) = Nat.gcd (gcd f) z.natAbs := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Finset.dvd_gcd fun j _ => Finset.gcd_dvd (b := some j) (mem_univ _)
    exact Finset.gcd_dvd (b := none) (mem_univ _)
  apply Finset.dvd_gcd
  rintro (_|j) _
  · exact Nat.gcd_dvd_right _ _
  exact dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd (b := j) (mem_univ _))

end BoxMoments.LocalHeights
