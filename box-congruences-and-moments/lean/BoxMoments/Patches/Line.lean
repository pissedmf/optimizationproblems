module

public import BoxMoments.Patches.Product

/-!
# Univariate parameters in a planar test

A parameter polynomial is independent of the second variable.
Substitution is compatible with any homomorphism from the
polynomial ring, in particular evaluation and composition.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Patch

open Polynomial

def line : ℤ[X] →+* Form :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

theorem line_X : line X = MvPolynomial.X 0 :=
  eval₂_X _ _

theorem line_C (k : ℤ) : line (C k) = MvPolynomial.C k :=
  eval₂_C _ _

theorem line_apply {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (x : R) (P : ℤ[X]) :
    substitute (f X) x (line P) = f P := by
  have he : (substitute (f X) x).comp line = f := by
    apply ringHom_ext
    · intro a
      have hc : C a = (a:ℤ[X]) := map_intCast C a
      rw [RingHom.comp_apply,line_C,substitute_C,hc,map_intCast]
    rw [RingHom.comp_apply,line_X,substitute_first]
  exact DFunLike.congr_fun he P

theorem line_degree (P : ℤ[X]) : (line P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul,map_pow,line_X,line_C]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_pow _ _).trans
  rw [MvPolynomial.totalDegree_X,mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem line_deriv (P : ℤ[X]) : MvPolynomial.pderiv 1 (line P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,line_X,line_C,Derivation.leibniz,
      MvPolynomial.pderiv_C,Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
    simp

def offset (P : ℤ[X]) : Form := MvPolynomial.X 1 - line P

theorem offset_apply {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (x : R) (P : ℤ[X]) :
    substitute (f X) x (offset P) = x-f P := by
  rw [offset,map_sub,substitute_second,line_apply]

theorem offset_degree (P : ℤ[X]) :
    (offset P).totalDegree ≤ max 1 P.natDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le_max (by simp) (line_degree P))

theorem offset_deriv (P : ℤ[X]) : MvPolynomial.pderiv 1 (offset P) = 1 := by
  rw [offset,map_sub,line_deriv,MvPolynomial.pderiv_X_self,sub_zero]

theorem offset_regular {p : ℕ} (hp : p.Prime) (P : ℤ[X]) (z : ℤ × ℤ) :
    RegularAt p (offset P) z := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨1,by rw [offset_deriv,map_one]; exact one_ne_zero⟩

end BoxMoments.Patch
