module

public import BoxMoments.Analysis.Cross

/-!
# A triangle of weight norms

The dimensions may differ and no counting factor occurs. Summing first
over the common label of the first two matrices leaves a tensor product.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def length (U : A × B → ℝ) (b : B) := √(∑ a, (U (a,b))^2)

theorem length_sq (U : A × B → ℝ) :
    ∑ b, (length U b)^2 = ∑ i, (U i)^2 := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun b _ => Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)

def value (U : A × B → ℝ) (V : A × C → ℝ) (W : B × C → ℝ) (x : A × B × C) :=
  U (x.1,x.2.1) * V (x.1,x.2.2) * W x.2

theorem trace (U : A × B → ℝ) (V : A × C → ℝ) (W : B × C → ℝ) (hw : ∀ b, 0 ≤ W b) :
    ∑ x, value U V W x ≤ √(∑ i, (U i)^2) * √(∑ i, (V i)^2) * √(∑ i, (W i)^2) := by
  let D (y : B × C) := length U y.1 * length V y.2
  have hd : ∑ y, (D y)^2 = (∑ i, (U i)^2) * ∑ i, (V i)^2 := by
    rw [← length_sq U,← length_sq V,Fintype.sum_prod_type,sum_mul]
    simp only [D,mul_pow,mul_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ y, D y * W y := by
      refine sum_le_sum fun y _ => ?_
      simp only [value,← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => U (a,y.1)) (fun a => V (a,y.2))) (hw y)
    _ ≤ √(∑ i, (D i)^2) * √(∑ i, (W i)^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by rw [hd,Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]

variable {T : Type*} [DecidableEq A]

def block (s : Finset T) (f : T → A) (w : T → ℂ) (a : A) := twoNorm (fibre s f a) w

theorem block_sq (s : Finset T) (f : T → A) (w : T → ℂ) :
    ∑ i, (block s f w i)^2 = mass s w := by
  simp only [block,twoNorm_sq,mass]
  exact sum_fiberwise _ _ _

end BoxMoments.Cycles
