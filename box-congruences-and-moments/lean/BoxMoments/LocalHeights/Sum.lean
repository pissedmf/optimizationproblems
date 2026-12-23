module

public import BoxMoments.LocalHeights.Content

/-!
# Contact summed over an arbitrary finite set of allowed reductions

The two-sided estimate is needed because the second minimum in a
partial coefficient comparison is subtracted from the first.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Metrics

variable {Ω ι : Type*} [Fintype ι] {s : ℕ → Ω → ℝ} {h : ℕ → Ω → Prop} {f : Ω → ι → ℤ}

def contact (m : ℕ) (T : Finset ℕ) := ∑ p ∈ T, (m.factorization p:ℝ) * Real.log p

theorem compare (D : Frames s h f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ h p z) →
      |contact (gcd (f z)) T - ∑ p ∈ T, -Real.log (s p z)| ≤ C := by
  choose B hB h0 hb using D.local_estimate
  refine ⟨∑ p ∈ D.bad, B p,sum_nonneg (fun i _ => hB i),fun z T ht => ?_⟩
  have hs : ∑ p ∈ T, B p ≤ ∑ p ∈ D.bad, B p := by
    calc
      _ = ∑ p ∈ T ∩ D.bad, B p := by
        symm
        exact sum_subset inter_subset_left fun p hp hu => h0 p (fun h => hu (mem_inter.mpr ⟨hp,h⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => hB p)
  rw [contact,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hs)
  intro p hp
  obtain ⟨hpr,hz⟩ := ht p hp
  obtain ⟨i,hm,hi,hc⟩ := hb p z hpr hz
  rw [largest hpr hi hm,neg_sub_neg,abs_sub_comm]
  exact hc

theorem lower (D : Frames s h f) (M : Effective s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ h p z) →
      contact (gcd (f z)) T ≤ M.height z + C := by
  obtain ⟨A,hA,ha⟩ := compare D
  obtain ⟨B,hB,hb⟩ := M.partial_height
  refine ⟨B+A,add_nonneg hB hA,fun z T ht => ?_⟩
  linarith only [(abs_le.mp (ha z T ht)).2,hb z T]

theorem difference {u : ℕ → Ω → ℝ} {v : Ω → ℤ}
    (D : Frames s h f) (E : Frames u h (fun z => extend (f z) (v z)))
    (M : Effective (fun p z => s p z / u p z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ h p z) →
      contact (gcd (f z)) T - contact (Nat.gcd (gcd (f z)) (v z).natAbs) T ≤ M.height z + C := by
  obtain ⟨A,hA,ha⟩ := compare D
  obtain ⟨B,hB,hb⟩ := compare E
  obtain ⟨C,hC,hc⟩ := M.partial_height
  refine ⟨A+B+C,add_nonneg (add_nonneg hA hB) hC,fun z T ht => ?_⟩
  have he := (abs_le.mp (hb z T ht)).1
  rw [gcd_extend] at he
  have hh : (∑ p ∈ T, -Real.log (s p z / u p z)) =
      (∑ p ∈ T, -Real.log (s p z)) - ∑ p ∈ T, -Real.log (u p z) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpr,hz⟩ := ht p hp
    rw [Real.log_div (D.positive p hpr z hz).ne' (E.positive p hpr z hz).ne',neg_sub,neg_sub_neg]
  have hv := hc z T
  rw [hh] at hv
  linarith only [he,hv,(abs_le.mp (ha z T ht)).2]

end BoxMoments.LocalHeights
