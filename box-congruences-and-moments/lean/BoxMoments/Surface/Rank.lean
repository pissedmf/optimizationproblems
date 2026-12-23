module

public import BoxMoments.Surface.Dimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The dimension of the family of maps

Projection to the coefficients of degrees b through b+c of the
first coordinate splits the linear part of the parametrization.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Surface

variable {b c : ℕ}

def parameters (c : ℕ) : (Fin (c+1) → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun := parameter
  map_add' v w := by
    simp [parameter,add_mul,sum_add_distrib]
  map_smul' r v := by
    simp [parameter,smul_sum,smul_eq_C_mul,mul_assoc]

theorem parameters_apply (v : Fin (c+1) → ℂ) : parameters c v = parameter v := rfl

def direction (b c : ℕ) : (Fin (c+1) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ[X]) where
  toFun v := four 0 (X^b*parameters c v)
  map_add' v w := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl|rfl|rfl|rfl <;> simp [four,mul_add] <;> ring
  map_smul' r v := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl|rfl|rfl|rfl <;> simp [four]

theorem translated (v : Fin (c+1) → ℂ) (b : ℕ) :
    family b (parameter v) = family b 0 + direction b c v := by
  funext i
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
    rfl|rfl|rfl|rfl <;> simp [family,four,direction,parameters_apply] <;> ring

theorem split (v : Fin (c+1) → ℂ) (b : ℕ) (i : Fin (c+1)) :
    (direction b c v 0).coeff (i.val + b) = v i := by
  simp [direction,four,parameters_apply,coeff_X_pow_mul,parameter_coeff]

theorem rank (b c : ℕ) :
    Module.finrank ℂ (LinearMap.range (direction b c)) = c+1 := by
  have h : Function.Injective (direction b c) := by
    intro v w hv
    funext i
    rw [← split v b i,← split w b i,hv]
  rw [LinearMap.finrank_range_of_inj h]
  simp

end BoxMoments.Surface
