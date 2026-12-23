module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Identifying a plane curve from a least-degree relation

Clear leading coefficients in division with respect to the second
variable. This gives the needed comparison of kernels without any
bound on the denominators of the polynomial paths.
-/

@[expose] public section

noncomputable section

open Polynomial Filter

namespace BoxMoments.Curves

structure Relations (K : Type*) [Field K] where
  vanishes : K[X][X] → Prop
  sub : ∀ {P Q}, vanishes P → vanishes Q → vanishes (P-Q)
  mul : ∀ {P Q}, vanishes (P*Q) ↔ vanishes P ∨ vanishes Q
  base : ∀ {P}, vanishes (C P) ↔ P = 0

namespace Relations

variable {K : Type*} [Field K] {I J : Relations K} {P Q : K[X][X]}

structure Least (I : Relations K) (P : K[X][X]) : Prop where
  nz : P ≠ 0
  eqn : I.vanishes P
  minimal : ∀ Q : K[X][X], Q ≠ 0 → I.vanishes Q → P.natDegree ≤ Q.natDegree

theorem choose (hp : P ≠ 0) (h : I.vanishes P) : ∃ Q, Least I Q := by
  classical
  let a (n : ℕ) := ∃ Q : K[X][X], Q ≠ 0 ∧ I.vanishes Q ∧ Q.natDegree = n
  have ha : ∃ n, a n := ⟨_,P,hp,h,rfl⟩
  obtain ⟨Q,hq,he,hd⟩ := Nat.find_spec ha
  refine ⟨Q,hq,he,fun R hr hm => ?_⟩
  rw [hd]
  exact Nat.find_min' ha ⟨R,hr,hm,rfl⟩

theorem Least.positive (h : Least I P) : 0 < P.natDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have he := h.eqn
  rw [eq_C_of_natDegree_eq_zero hd,I.base] at he
  exact h.nz (by rw [eq_C_of_natDegree_eq_zero hd,he,C_0])

theorem lower (hp : P ≠ 0) (hq : Q ≠ 0) (hd : P.natDegree ≤ Q.natDegree) :
    ∃ M : K[X][X], (C P.leadingCoeff * Q - M * P).degree < Q.degree := by
  classical
  let M := monomial (Q.natDegree - P.natDegree) Q.leadingCoeff
  have hl := leadingCoeff_ne_zero.mpr hp
  have hr := leadingCoeff_ne_zero.mpr hq
  have hn : M ≠ 0 := leadingCoeff_ne_zero.mp (by unfold M; rwa [leadingCoeff_monomial])
  have hc := mul_ne_zero (C_ne_zero.mpr hl) hq
  have he : (C P.leadingCoeff * Q).degree = Q.degree := by
    rw [degree_eq_natDegree hc,natDegree_C_mul hl,degree_eq_natDegree hq]
  refine ⟨M,lt_of_lt_of_eq (degree_sub_lt_left ?_ hc ?_) he⟩
  · rw [he,degree_eq_natDegree hq,degree_eq_natDegree (mul_ne_zero hn hp),natDegree_mul hn hp]
    unfold M
    rw [natDegree_monomial,ite_eq_right hr,Nat.sub_add_cancel hd]
  · unfold M
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_monomial,mul_comm]

theorem Least.multiple (h : Least I P) (hq : I.vanishes Q) :
    ∃ c : K[X], c ≠ 0 ∧ P ∣ C c * Q := by
  classical
  induction Q using WellFounded.induction (InvImage.wf (fun F : K[X][X] => F.degree) wellFounded_lt) with
  | h Q ih =>
    by_cases h0 : Q = 0
    · exact ⟨1,one_ne_zero,by rw [h0,mul_zero]; exact dvd_zero _⟩
    obtain ⟨M,hm⟩ := lower h.nz h0 (h.minimal _ h0 hq)
    obtain ⟨c,hc,he⟩ := ih _ hm (I.sub (I.mul.mpr (.inr hq)) (I.mul.mpr (.inr h.eqn)))
    refine ⟨c*P.leadingCoeff,mul_ne_zero hc (leadingCoeff_ne_zero.mpr h.nz),?_⟩
    rw [_root_.map_mul,mul_assoc]
    rw [mul_sub,dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_left P M) (C c))] at he
    exact he

theorem Least.transfer (h : Least I P) (hj : J.vanishes P) (hq : I.vanishes Q) :
    J.vanishes Q := by
  obtain ⟨c,hc,U,hu⟩ := h.multiple hq
  have he := J.mul.mpr (Or.inl hj : J.vanishes P ∨ J.vanishes U)
  rw [← hu,J.mul,J.base] at he
  exact he.resolve_left hc

theorem Least.same (h : Least I P) (hj : J.vanishes P) (Q : K[X][X]) :
    J.vanishes Q ↔ I.vanishes Q := by
  obtain ⟨R,hr⟩ := choose h.nz hj
  obtain ⟨c,hc,U,hu⟩ := hr.multiple hj
  have he := I.mul.mpr (Or.inr h.eqn : I.vanishes (C c) ∨ I.vanishes P)
  rw [hu,I.mul] at he
  have hn := mul_ne_zero (C_ne_zero.mpr hc) h.nz
  rw [hu] at hn
  have hU := right_ne_zero_of_mul hn
  have hd := congrArg natDegree hu
  rw [natDegree_C_mul hc,natDegree_mul hr.nz hU] at hd
  have hi := hr.positive
  have h' : I.vanishes R := he.resolve_right fun h₁ => by
    have := h.minimal _ hU h₁
    omega
  exact ⟨hr.transfer h',h.transfer hj⟩

end Relations

end BoxMoments.Curves
