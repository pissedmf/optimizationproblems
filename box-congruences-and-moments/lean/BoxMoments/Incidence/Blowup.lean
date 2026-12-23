module

public import BoxMoments.Incidence.Factor
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The ordinary blowup chart in normal coordinates

There are n+1 normal variables. The untouched tangent variables would
add an identity block. The centre ideal becomes principal and the
Jacobian contributes n copies of the exceptional divisor.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Incidence.Blowup

abbrev Ring (n : ℕ) := MvPolynomial (Fin (n+1)) ℤ

variable (n : ℕ)

def pull (j : Fin (n+1)) : Ring n := if j = 0 then X 0 else X 0 * X j

theorem ideal : Ideal.span (Set.range (pull n)) = Ideal.span {(X 0 : Ring n)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    unfold pull
    split
    · exact dvd_refl _
    exact dvd_mul_right _ _
  apply Ideal.span_mono
  exact Set.singleton_subset_iff.mpr ⟨0,by simp [pull]⟩

def jac := minor (pull n) (Function.Embedding.refl _)

theorem triangular : (jac n).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  have hi := (Fin.zero_le j).trans_lt hij
  change pderiv i (pull n j) = 0
  by_cases hj : j = 0
  · rw [pull,ite_eq_left hj,pderiv_X_of_ne hi.ne]
  rw [pull,ite_eq_right hj,pderiv_mul,pderiv_X_of_ne hi.ne,pderiv_X_of_ne hij.ne,zero_mul,mul_zero,add_zero]

theorem determinant : (jac n).det = X 0 ^ n := by
  rw [Matrix.det_of_isUpperTriangular (triangular n),Fin.prod_univ_succ]
  have h0 : jac n 0 0 = 1 := by
    change pderiv 0 (pull n 0) = _
    rw [pull,ite_eq_left rfl,pderiv_X_self]
  have hs (i : Fin n) : jac n i.succ i.succ = X 0 := by
    change pderiv i.succ (pull n i.succ) = _
    rw [pull,ite_eq_right (Fin.succ_ne_zero _),pderiv_mul,pderiv_X_of_ne (Fin.succ_ne_zero _).symm,
      pderiv_X_self,zero_mul,mul_one,zero_add]
  simp only [h0,hs,prod_const,card_univ,Fintype.card_fin,one_mul]

def order := degreeOf 0 (jac n).det

theorem order_eq : order n = n := by
  rw [order,determinant,degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self,mul_one]

end BoxMoments.Incidence.Blowup
