module

public import BoxMoments.Geometry.Precision
public import BoxMoments.Metrics.Effective

/-!
# Logarithmic frames over the rationals

A frame consists of the negative logarithms of the norms of a
nonzero generator at infinity and at the finite places. Only finitely
many entries at finite places can be nonzero. Indices other than primes
are reserved for zero entries.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sections

open Geometry Metrics

abbrev Frame := ℝ × (ℕ →₀ ℝ)

def total : Frame →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ _ _ +
    (Finsupp.linearCombination ℝ (fun _ : ℕ => (1:ℝ))).comp (LinearMap.snd ℝ _ _)

theorem total_formula (f : Frame) (S : Finset ℕ) (hf : f.2.support ⊆ S) :
    total f = f.1 + ∑ p ∈ S, f.2 p := by
  change f.1 + (Finsupp.linearCombination ℝ (fun _ : ℕ => (1:ℝ))) f.2 = _
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hf]
  · simp
  simp

def integer (n : ℕ) : Frame :=
  (-Real.log n,Finsupp.onFinset n.primeFactors (fun p => (n.factorization p:ℝ) * Real.log p)
    (by
      intro p hp
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact fun h => hp (by simp [h])))

theorem integer_total {n : ℕ} (hn : 0 < n) : total (integer n) = 0 := by
  have hs : (integer n).2.support ⊆ n.primeFactors := by
    simp only [integer]
    exact Finsupp.support_onFinset_subset
  rw [total_formula _ n.primeFactors hs]
  simp only [integer,Finsupp.onFinset_apply]
  rw [← log_factors hn hn (dvd_refl n),neg_add_cancel]

def principal (x : ℚ) : Frame := integer x.num.natAbs - integer x.den

theorem product_formula {x : ℚ} (hx : x ≠ 0) : total (principal x) = 0 := by
  rw [principal,map_sub,integer_total (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)),
    integer_total x.den_pos,sub_zero]

theorem arch {x : ℚ} (hx : x ≠ 0) :
    (principal x).1 = -Real.log |(x:ℝ)| := by
  have hn := Rat.num_ne_zero.mpr hx
  have he : |(x:ℝ)| = |(x.num:ℝ)| / x.den := by
    have hh := congrArg (Rat.cast : ℚ → ℝ) (Rat.num_div_den x)
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at hh
    rw [← hh,abs_div,abs_of_nonneg (show (0:ℝ) ≤ x.den by positivity)]
  rw [he,Real.log_div (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
    (Nat.cast_ne_zero.mpr x.den_pos.ne')]
  have he' : (x.num.natAbs:ℝ) = |(x.num:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [principal,integer,Prod.fst_sub,he']
  ring

theorem finite_integer {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    (integer n.natAbs).2 p = -Real.log (size p n) := by
  simp only [integer,Finsupp.onFinset_apply,size,padicNorm.eq_zpow_of_ne_zero
    (Int.cast_ne_zero.mpr hn),padicValRat.of_int,Rat.cast_zpow,Rat.cast_natCast,Real.log_zpow,
    Int.cast_neg,Int.cast_natCast,Nat.factorization_def _ hp]
  unfold padicValInt
  ring

theorem finite {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0) :
    (principal x).2 p = -Real.log (padicNorm p x:ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := Rat.num_ne_zero.mpr hx
  have hd : (x.den:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_pos.ne'
  have he := finite_integer hp hd
  rw [Int.natAbs_natCast] at he
  have hh : padicNorm p x = padicNorm p (x.num:ℚ) / padicNorm p ((x.den:ℤ):ℚ) := by
    rw [← padicNorm.div,Int.cast_natCast,Rat.num_div_den]
  rw [hh,Rat.cast_div,Real.log_div
    (Rat.cast_ne_zero.mpr (padicNorm.ne_zero (Int.cast_ne_zero.mpr hn)))
    (Rat.cast_ne_zero.mpr (padicNorm.ne_zero (Int.cast_ne_zero.mpr hd)))]
  simp only [principal,Prod.snd_sub,sub_apply,finite_integer hp hn,he,size]
  ring

end BoxMoments.Sections
