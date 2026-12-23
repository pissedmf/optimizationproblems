module

public import BoxMoments.Surface.Curves
public import Mathlib.Basic.Complex.Basic

/-!
# Fourth roots of unity and the family with common contact

Write the four coordinates in the order 1, −1, i, −i. At the special
point every polynomial path in the product fibre is constant. Varying
the coefficients of z gives an injective family of polynomial maps.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Surface

section
variable {R : Type} [CommRing R] [Algebra ℂ R]

def four (a u : R) : Fin 4 → R :=
  ![a+u,-a+u,algebraMap ℂ R Complex.I * a-u,-(algebraMap ℂ R Complex.I * a)-u]

theorem sum_four (a u : R) : ∑ i, four a u i = 0 := by
  rw [Fin.sum_univ_four]
  simp [four]
  ring

theorem product_four (a u : R) : ∏ i, four a u i = u^4-a^4 := by
  let j := algebraMap ℂ R Complex.I
  have hj : j^2 = -1 := by rw [show j = _ from rfl,← map_pow,Complex.I_sq,map_neg,map_one]
  rw [Fin.prod_univ_four]
  change (a+u)*(-a+u)*(j*a-u)*(-(j*a)-u) = _
  linear_combination (a^4 - a^2*u^2) * hj

end

variable {b c : ℕ}

def family (b : ℕ) (z : ℂ[X]) : Fin 4 → ℂ[X] :=
  four (1+X) (X^b*z)

theorem contact (b : ℕ) (z : ℂ[X]) :
    (∏ i, family b z i) + (1+X)^4 = X^(4*b)*z^4 := by
  rw [family,product_four,sub_add_cancel,mul_pow,← pow_mul,Nat.mul_comm]

theorem initial (hb : 0 < b) (z : ℂ[X]) (i : Fin 4) :
    (family b z i).eval 0 = four (1:ℂ) 0 i := by
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
    rfl|rfl|rfl|rfl <;> simp [family,four,zero_pow hb.ne']

theorem no_path (P : Fin 4 → ℂ[X]) (h : ∏ i, P i = C (-1)) :
    ∀ i, (P i).natDegree = 0 := by
  intro i
  have hu : IsUnit (∏ i, P i) := by rw [h,isUnit_C]; exact isUnit_iff_ne_zero.mpr (by simp)
  exact natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit (dvd_prod_of_mem P (mem_univ i)) hu)

theorem budget (hb : 0 < b) {z : ℂ[X]} (hz : z.natDegree ≤ c) (i : Fin 4) :
    (family b z i).natDegree ≤ b+c := by
  have ha : (1 + X : ℂ[X]).natDegree ≤ b+c :=
    natDegree_add_le_of_degree_le (by simp) (by rw [natDegree_X]; omega)
  have hu : (X^b*z).natDegree ≤ b+c :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have hI : (algebraMap ℂ ℂ[X] Complex.I * (1+X)).natDegree ≤ b+c :=
    (natDegree_C_mul_le Complex.I _).trans ha
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
    rfl|rfl|rfl|rfl
  · exact natDegree_add_le_of_degree_le ha hu
  · exact natDegree_add_le_of_degree_le (by rw [natDegree_neg]; exact ha) hu
  · exact (natDegree_sub_le_of_le hI hu).trans_eq (max_self _)
  · have hneg := (natDegree_neg _).trans_le hI
    exact (natDegree_sub_le_of_le hneg hu).trans_eq (max_self _)

def parameter (v : Fin (c+1) → ℂ) := ∑ i, C (v i) * X^i.val

theorem parameter_degree (v : Fin (c+1) → ℂ) : (parameter v).natDegree ≤ c := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ i.isLt

theorem parameter_coeff (v : Fin (c+1) → ℂ) (i : Fin (c+1)) :
    (parameter v).coeff i.val = v i := by
  rw [parameter,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_pow,Fin.val_inj]

theorem independent (b c : ℕ) :
    Function.Injective (fun v : Fin (c+1) → ℂ => family b (parameter v)) := by
  intro v w h
  have hh : (1+X)+X^b*parameter v = (1+X)+X^b*parameter w := congrFun h 0
  have he := mul_left_cancel₀ (pow_ne_zero b X_ne_zero) (add_left_cancel hh)
  funext i
  rw [← parameter_coeff v i,← parameter_coeff w i,he]

end BoxMoments.Surface
