module

public import BoxMoments.Divisors.Family

/-!
# Normalizing integer polynomial families and their leading ratios
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open BoxMoments.Pairing.Local

namespace BoxMoments.Divisors

variable {α : Type*} {m n i p : ℕ} {z : ℤ}

theorem unit_nonzero (h : Regular p z) : (z:ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (by rintro rfl; exact h (dvd_zero _))

theorem exact_nonzero (h : Exact p i z) : (z:ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (by rintro rfl; exact h.2 (dvd_zero _))

theorem norm_of_dvd [Fact p.Prime] (h : (p:ℤ)^i ∣ z) :
    padicNorm p z ≤ padicNorm p ((p:ℚ)^i) := by
  obtain ⟨q,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)

theorem norm_of_exact [Fact p.Prime] (h : Exact p i z) :
    padicNorm p z = padicNorm p ((p:ℚ)^i) := by
  conv_lhs => rw [← h.restore]
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,padicNorm.mul,
    (padicNorm.int_eq_one_iff _).mpr h.unit,mul_one]

theorem norm_of_unit [Fact p.Prime] (h : Regular p z) (x : ℚ) :
    padicNorm p (x/z) = padicNorm p x := by
  rw [padicNorm.div,(padicNorm.int_eq_one_iff _).mpr h,div_one]

def pack (m : ℕ) (F : α → ℤ[X]) : (α → ℚ)[X] :=
  ∑ i ∈ range (m+1), C (fun a => (F a).coeff i / ((F a).coeff 0:ℚ)) * X^i

theorem pack_coeff {F : α → ℤ[X]} (h : ∀ a, (F a).natDegree = m)
    (i : ℕ) (a : α) : (pack m F).coeff i a = (F a).coeff i / ((F a).coeff 0:ℚ) := by
  rw [pack,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  by_cases hi : i < m+1
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi,coeff_eq_zero_of_natDegree_lt (by rw [h]; omega)]
    simp

theorem pack_bound {F : α → ℤ[X]} (h : ∀ a, (F a).natDegree = m) :
    (pack m F).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  funext a
  rw [pack_coeff h,coeff_eq_zero_of_natDegree_lt (by rw [h]; exact hj)]
  simp

theorem pack_at {F : α → ℤ[X]} (h : ∀ a, (F a).natDegree = m) (a : α) :
    (pack m F).map (point a) =
      C (((F a).coeff 0 : ℚ)⁻¹) * (F a).map (Int.castRingHom ℚ) := by
  ext i
  rw [coeff_map,coeff_C_mul,coeff_map]
  change (pack m F).coeff i a = _ * ((F a).coeff i:ℚ)
  rw [pack_coeff h,div_eq_mul_inv,mul_comm]

theorem pack_mul {F G : α → ℤ[X]} (hf : ∀ a, (F a).natDegree = m)
    (hg : ∀ a, (G a).natDegree = n) (j : ℕ) (a : α) :
    (pack m F * pack n G).coeff j a =
      (F a*G a).coeff j / (((F a).coeff 0:ℚ)*(G a).coeff 0) := by
  change point a ((pack m F * pack n G).coeff j) = _
  rw [← coeff_map,Polynomial.map_mul,pack_at hf,pack_at hg,mul_mul_mul_comm,
    ← _root_.map_mul,← Polynomial.map_mul,coeff_C_mul,coeff_map,div_eq_mul_inv,mul_inv]
  exact mul_comm _ _

theorem pack_zero {p : α → ℕ} {F : α → ℤ[X]} (hf : ∀ a, (F a).natDegree = m)
    (hu : ∀ a, Regular (p a) ((F a).coeff 0)) :
    (pack m F).coeff 0 = 1 := by
  funext a
  rw [pack_coeff hf]
  exact div_self (unit_nonzero (hu a))

theorem pack_small {p : α → ℕ} {F : α → ℤ[X]} (hp : ∀ a, (p a).Prime)
    (hf : ∀ a, (F a).natDegree = m) (hu : ∀ a, Regular (p a) ((F a).coeff 0)) (i : ℕ) :
    Small p ((pack m F).coeff i) := by
  intro a
  have : Fact (p a).Prime := ⟨hp a⟩
  rw [pack_coeff hf,norm_of_unit (hu a)]
  exact padicNorm.of_int _

end BoxMoments.Divisors
