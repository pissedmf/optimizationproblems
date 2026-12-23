module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A determinant with a common polar part

In a top exterior product, at most one row can contribute a multiple
of the same differential. This identity works over a commutative ring
and does not require the regular matrix to be invertible.
-/

@[expose] public section

open Finset Matrix

namespace BoxMoments.Discrepancy

variable {I R : Type*} [DecidableEq I] [CommRing R]
  (A : Matrix I I R) (u v : I → R)

def rows (s : Finset I) : Matrix I I R :=
  Matrix.of fun i => if i ∈ s then A i + u i • v else A i

theorem rows_empty : rows A u v ∅ = A := by
  ext i j
  simp [rows]

theorem rows_insert (s : Finset I) (i : I) :
    rows A u v (insert i s) = (rows A u v s).updateRow i (A i + u i • v) := by
  ext j k
  by_cases h : j = i <;> simp [rows,h,Matrix.updateRow_apply]

theorem outside {s : Finset I} {i : I} (hi : i ∉ s) : rows A u v s i = A i :=
  ite_eq_right hi

variable [Fintype I]

theorem det_replace (s : Finset I) (k : I) :
    ((rows A u v s).updateRow k v).det = (A.updateRow k v).det := by
  induction s using Finset.induction_on with
  | empty => rw [rows_empty]
  | @insert i s hi ih =>
    rw [rows_insert]
    by_cases h : i = k
    · rw [h,updateRow_idem,ih]
    rw [updateRow_comm _ h]
    have he := ((rows A u v s).updateRow k v).det_updateRow_add_smul_self h (u i)
    rw [updateRow_ne h,updateRow_self,outside A u v hi] at he
    exact he.trans ih

theorem det_partial (s : Finset I) :
    (rows A u v s).det = A.det + ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty => rw [rows_empty,sum_empty,add_zero]
  | @insert i s hi ih =>
    have he : (rows A u v s).updateRow i (A i) = rows A u v s := by
      simpa only [outside A u v hi] using (rows A u v s).updateRow_eq_self i
    rw [rows_insert,det_updateRow_add,he,det_updateRow_smul,det_replace,ih,
      sum_insert hi,add_assoc,add_comm (∑ j ∈ s, _)]

theorem det_rankOne :
    (A + vecMulVec u v).det = A.det + ∑ i, u i * (A.updateRow i v).det := by
  have he : rows A u v univ = A + vecMulVec u v := by
    ext i j
    simp [rows,vecMulVec]
  rw [← he,det_partial]

end BoxMoments.Discrepancy
