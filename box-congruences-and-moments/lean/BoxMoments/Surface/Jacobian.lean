module

public import BoxMoments.Surface.Boundary
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Differential in a generic boundary chart

In the first three coordinates the chart is triangular. The two
remaining variables contribute one power of s each when their pencil
has a pole. The substitution s = 1/v contributes −s².
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Surface.Boundary

abbrev Affine := MvPolynomial (Fin 3) ℂ

def xyz (e : Fin 3) (i : Fin 3) : Affine :=
  if i ≤ e then X i else X i * X 0

def toRow : Affine →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp C) ![Polynomial.X,Polynomial.C (X 0),Polynomial.C (X 1)]

theorem toRow_xyz (e i : Fin 3) : toRow (xyz e i) = row e i.castSucc := by
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl
  · simp [xyz,toRow,row]
  · change _ = entry e 0
    rw [xyz,entry]
    split_ifs with hi hj hj
    · simp [toRow]
    · omega
    · omega
    · simp [toRow]
  · change _ = entry e 1
    rw [xyz,entry]
    split_ifs with hi hj hj
    · simp [toRow]
    · omega
    · omega
    · simp [toRow]

def jac (e : Fin 3) : Matrix (Fin 3) (Fin 3) Affine :=
  Matrix.of fun i j => pderiv i (xyz e j)

theorem triangular (e : Fin 3) : (jac e).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  change pderiv i (xyz e j) = 0
  have hi := (Fin.zero_le j).trans_lt hij
  unfold xyz
  split
  · rw [pderiv_X_of_ne hij.ne]
  rw [pderiv_mul,pderiv_X_of_ne hij.ne,pderiv_X_of_ne hi.ne,zero_mul,mul_zero,zero_add]

theorem diagonal (e i : Fin 3) : jac e i i = if i ≤ e then 1 else X 0 := by
  change pderiv i (xyz e i) = _
  unfold xyz
  split
  · rw [pderiv_X_self]
  next hi =>
    have hn := (Fin.zero_le e).trans_lt (lt_of_not_ge hi)
    rw [pderiv_mul,pderiv_X_self,pderiv_X_of_ne hn.ne,one_mul,mul_zero,add_zero]

theorem det (e : Fin 3) : (jac e).det = X 0 ^ (2-e.val) := by
  rw [Matrix.det_of_isUpperTriangular (triangular _),Fin.prod_univ_three]
  simp only [diagonal]
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) e with rfl|rfl|rfl <;>
    simp (config := { decide := true }) [pow_two]

theorem inverse_derivative {F : Type} [Field F] {s v d : F}
    (h : s*v = 1) (hd : d*v+s = 0) : d = -s^2 := by
  linear_combination s * hd - d * h

def localJac (e : Fin 3) : Matrix (Fin 3) (Fin 3) Affine :=
  Matrix.of fun i j => (if i = 0 then -X 0 ^ 2 else 1) * jac e i j

theorem local_order (e : Fin 3) : (localJac e).det = -X 0 ^ (4-e.val) := by
  rw [localJac,Matrix.det_mul_column,Fin.prod_univ_three,det]
  simp only [ite_true,ite_eq_right (show (1:Fin 3) ≠ 0 by decide),
    ite_eq_right (show (2:Fin 3) ≠ 0 by decide),mul_one,neg_mul,← pow_add]
  congr 2
  omega

def canonicalPole (A : Label) := (toRow (localJac (size A)).det).natDegree

theorem canonical (A : Label) : canonicalPole A = 4-A.val.card := by
  rw [canonicalPole,local_order,map_neg,map_pow,Polynomial.natDegree_neg]
  simp [toRow,size]

end BoxMoments.Surface.Boundary
