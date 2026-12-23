module

public import BoxMoments.Surface.Global

/-!
# Names of the eleven strict boundary classes

Identify the coordinate vectors individually in the two-stage
description. In particular the strict plane loses the exceptional
divisor of each centre exactly once.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Surface.Boundary

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem center_ne {m n : ℕ} (A : Centers m) (B : Centers n) (h : m ≠ n) :
    A.val ≠ B.val := by
  intro he
  exact h (A.property.symm.trans ((congrArg (fun L : Label => L.val.card) he).trans B.property))

theorem exceptional_ne {n : ℕ} (A : Centers n) (h : n ≠ 0) : A.val ≠ infinity :=
  center_ne A (⟨infinity,rfl⟩ : Centers 0) h

namespace Tower

variable (B : Tower E F)

theorem point_prime (P : Centers 2) :
    B.prime P.val = B.lines.pull (B.points.exceptional P) := by
  rw [prime,B.formula,Pi.single_eq_of_ne (exceptional_ne P (by decide)).symm]
  have he (L : Centers 1) : L.val ≠ P.val := center_ne L P (by decide)
  simp only [sub_zero,Pi.single_eq_of_ne (he _),zero_smul,sum_const_zero,add_zero,map_zero,
    zero_add]
  rw [sum_eq_single_of_mem P (mem_univ _),Pi.single_eq_same,one_smul]
  intro Q _ h
  rw [Pi.single_eq_of_ne (mt Subtype.ext h),zero_smul]

theorem line_prime (L : Centers 1) : B.prime L.val = B.lines.exceptional L := by
  rw [prime,B.formula,Pi.single_eq_of_ne (exceptional_ne L (by decide)).symm]
  have he (P : Centers 2) : P.val ≠ L.val := center_ne P L (by decide)
  simp only [sub_zero,Pi.single_eq_of_ne (he _),zero_smul,sum_const_zero,map_zero,zero_add]
  rw [sum_eq_single_of_mem L (mem_univ _),Pi.single_eq_same,one_smul]
  intro Q _ h
  rw [Pi.single_eq_of_ne (mt Subtype.ext h),zero_smul]

theorem plane_prime : B.prime infinity = B.hyperplane - B.pointSum - B.lineSum := by
  have hp (P : Centers 2) : P.val ≠ infinity := exceptional_ne P (by decide)
  have hl (L : Centers 1) : L.val ≠ infinity := exceptional_ne L (by decide)
  rw [prime,B.formula,Pi.single_eq_same]
  simp only [Pi.single_eq_of_ne (hp _),Pi.single_eq_of_ne (hl _),zero_add,neg_smul,
    one_smul,sum_neg_distrib,map_add,map_neg,map_sum,hyperplane,pointSum,lineSum,sub_eq_add_neg]

end Tower

end BoxMoments.Surface.Boundary
