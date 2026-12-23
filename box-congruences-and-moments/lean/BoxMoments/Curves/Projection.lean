module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projecting relations to the coefficient field

Select a linear functional which detects a nonzero coefficient.
Evaluation at ground-field points commutes with this projection.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Curves

section Truncate

variable {A B : Type*} [CommRing A] [CommRing B]

def project (f : A → B) (p : A[X]) : B[X] :=
  ∑ i ∈ range (p.natDegree+1), C (f (p.coeff i))*X^i

theorem project_coeff (f : A → B) (hf : f 0 = 0) (p : A[X]) (n : ℕ) :
    (project f p).coeff n = f (p.coeff n) := by
  rw [project,finsetSum_coeff]
  by_cases hn : n ≤ p.natDegree
  · rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn),hf]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem project_zero (f : A → B) (hf : f 0 = 0) : project f 0 = 0 := by
  ext n
  rw [project_coeff f hf,coeff_zero,coeff_zero,hf]

theorem project_degree (f : A → B) (hf : f 0 = 0) (p : A[X]) :
    (project f p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun i hi => by rw [project_coeff f hf,coeff_eq_zero_of_natDegree_lt hi,hf]

end Truncate

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem project_eval (f : L →ₗ[K] K) (p : L[X]) (x : K) :
    (project f p).eval x = f (p.eval (algebraMap K L x)) := by
  rw [project,eval_finsetSum,eval_eq_sum_range,_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,← _root_.map_pow,mul_comm (p.coeff i),
    ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem project_eval_two (f : L →ₗ[K] K) (P : L[X][X]) (x y : K) :
    (project (project f) P).evalEval x y =
      f (P.evalEval (algebraMap K L x) (algebraMap K L y)) := by
  rw [project,evalEval_finsetSum,← eval₂_evalRingHom (algebraMap K L x),
    eval₂_eq_sum_range,_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [evalEval_mul,evalEval_C,project_eval,evalEval_pow,evalEval_X,← _root_.map_pow]
  change _ = f ((P.coeff i).eval _ * _)
  rw [mul_comm _ (algebraMap K L (y^i)),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem project_relation (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {P : L[X][X]} (hp : P ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧
      ∀ x y : K, P.evalEval (algebraMap K L x) (algebraMap K L y) = 0 → Q.evalEval x y = 0 := by
  have hn := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K hn
  refine ⟨project (project f) P,?_,project_degree _ (project_zero _ (map_zero f)) _,
    fun x y h => by rw [project_eval_two,h,map_zero]⟩
  intro he
  have hm := congrArg (fun R : K[X][X] =>
    (R.coeff P.natDegree).coeff P.leadingCoeff.natDegree) he
  simp only [project_coeff _ (project_zero _ (map_zero f)),project_coeff _ (map_zero f),
    coeff_natDegree,coeff_zero] at hm
  exact hf hm

end BoxMoments.Curves
