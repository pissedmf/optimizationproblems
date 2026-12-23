module

public import BoxMoments.Metrics.Norm
public import BoxMoments.Geometry.Precision

/-!
# Comparing local metrics to generators of a divisor ideal

The geometric inputs are an equality in integral frames at good
places and a continuous strictly positive ratio on a compact set at
each remaining place. The ratio may extend over points of the divisor.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Metrics

variable {Ω ι : Type*}

structure Ratio (s : Ω → ℝ) (h : Ω → Prop) (f : Ω → ι → ℤ) (p : ℕ) where
  X : Type
  [topology : TopologicalSpace X]
  K : Set X
  compact : IsCompact K
  ratio : X → ℝ
  cont : ContinuousOn ratio K
  pos : ∀ x ∈ K, 0 < ratio x
  represents : ∀ z, h z → ∃ x ∈ K, ∃ i, size p (f z i) = ratio x * s z ∧
    ∀ j, size p (f z j) ≤ size p (f z i)

attribute [instance] Ratio.topology

structure Frames (s : ℕ → Ω → ℝ) (h : ℕ → Ω → Prop) (f : Ω → ι → ℤ) where
  bad : Finset ℕ
  integral : ∀ p ∉ bad, p.Prime → ∀ z, h p z → ∃ i, size p (f z i) = s p z ∧
    ∀ j, size p (f z j) ≤ size p (f z i)
  other : ∀ p ∈ bad, Ratio (s p) (h p) f p
  positive : ∀ p, p.Prime → ∀ z, h p z → 0 < s p z

variable {s : ℕ → Ω → ℝ} {h : ℕ → Ω → Prop} {f : Ω → ι → ℤ}

theorem Frames.local_estimate (D : Frames s h f) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (p ∉ D.bad → C = 0) ∧ ∀ z, p.Prime → h p z →
      ∃ i, (∀ j, size p (f z j) ≤ size p (f z i)) ∧ 0 < size p (f z i) ∧
        |Real.log (size p (f z i)) - Real.log (s p z)| ≤ C := by
  by_cases hp : p ∈ D.bad
  · let A := D.other p hp
    obtain ⟨B,hB,ht⟩ := compact_log A.compact A.ratio A.cont A.pos
    refine ⟨B,hB,fun hn => (hn hp).elim,fun z hpr hz => ?_⟩
    obtain ⟨x,hx,i,he,hm⟩ := A.represents z hz
    have hu := D.positive p hpr z hz
    refine ⟨i,hm,he.symm ▸ mul_pos (A.pos x hx) hu,?_⟩
    rw [he,Real.log_mul (A.pos x hx).ne' hu.ne',add_sub_cancel_right]
    exact ht x hx
  refine ⟨0,le_rfl,fun _ => rfl,fun z hpr hz => ?_⟩
  obtain ⟨i,he,hm⟩ := D.integral p hp hpr z hz
  exact ⟨i,hm,he.symm ▸ D.positive p hpr z hz,by rw [he,sub_self,abs_zero]⟩

theorem Frames.contact (D : Frames s h f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Ω) (q : ℕ), 0 < q → (∀ p ∈ q.primeFactors, h p z) →
      (∀ i, (q : ℤ) ∣ f z i) →
      Real.log q ≤ (∑ p ∈ q.primeFactors, -Real.log (s p z)) + B := by
  choose C hC h0 hs using D.local_estimate
  refine ⟨∑ p ∈ D.bad, C p,sum_nonneg (fun p _ => hC p),?_⟩
  intro z q hq hh hd
  have hl (p) (hp : p ∈ q.primeFactors) :
      (q.factorization p : ℝ) * Real.log p ≤ -Real.log (s p z) + C p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,_,hi,he⟩ := hs p z hpr (hh _ hp)
    have hm : (p:ℤ)^q.factorization p ∣ f z i := by
      rw [← Nat.cast_pow]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd q p)) (hd i)
    have hv := Real.log_le_log hi (size_le hpr hm)
    rw [Real.log_inv,Real.log_pow] at hv
    linarith only [hv,(abs_le.mp he).1]
  rw [Geometry.log_factors hq hq (dvd_refl q)]
  apply (sum_le_sum hl).trans
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  calc
    _ = ∑ p ∈ q.primeFactors ∩ D.bad, C p := by
      symm
      apply sum_subset inter_subset_left
      exact fun p hp ht => h0 p (fun hb => ht (mem_inter.mpr ⟨hp,hb⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => hC p)

end BoxMoments.Metrics
