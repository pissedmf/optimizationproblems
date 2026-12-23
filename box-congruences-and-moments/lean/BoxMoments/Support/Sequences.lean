module

public import BoxMoments.Asymptotic.Clearing
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Integral equations with small coefficients

A polynomial over the field of bounded-height germs can be represented,
up to one nonzero scalar, by a polynomial in integer sequences of
polynomial size. Evaluation and reduction to a single index commute.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Asymptotic.Scale

variable {ι : Type*} (S : Scale)

/-- The map to the field of fractions inside the ambient ultraproduct. -/
def reduce : S.source →+* S.ground :=
  S.value.codRestrict S.ground fun x => (show S.Small (S.value x) from x.property).mem

variable {S}

theorem reduce_ne {a : S.source} : S.reduce a ≠ 0 ↔ ∀ᶠ i in U, S.read i a ≠ 0 := by
  rw [← read_ne]
  exact not_congr (Subtype.ext_iff (a1 := S.reduce a) (a2 := (0 : S.ground)))

theorem reduce_zero {a : S.source} : S.reduce a = 0 ↔ ∀ᶠ i in U, S.read i a = 0 := by
  rw [← not_ne_iff,reduce_ne]
  push Not
  rfl

theorem reduce_equal {a b : S.source} :
    S.reduce a = S.reduce b ↔ ∀ᶠ i in U, S.read i a = S.read i b := by
  simpa only [map_sub,sub_eq_zero] using (reduce_zero (S := S) (a := a - b))

theorem fraction (x : S.ground) : ∃ d : S.source, S.reduce d ≠ 0 ∧
    ∃ a : S.source, S.reduce a = S.reduce d * x := by
  obtain ⟨d,hd,a,ha⟩ := S.clears x
  exact ⟨d,reduce_ne.mpr (read_ne.mp hd),a,Subtype.ext ha⟩

theorem polynomial (f : MvPolynomial ι S.ground) :
    ∃ d : S.source, S.reduce d ≠ 0 ∧ ∃ F : MvPolynomial ι S.source,
      MvPolynomial.map S.reduce F = C (S.reduce d) * f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d,hd,b,hb⟩ := fraction a
    exact ⟨d,hd,C b,by rw [map_C,hb,map_mul]⟩
  | add f g hf hg =>
    obtain ⟨d,hd,F,hF⟩ := hf
    obtain ⟨e,he,G,hG⟩ := hg
    refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he,C e * F + C d * G,?_⟩
    rw [map_add,map_mul,map_mul,hF,hG,map_C,map_C,map_mul,map_mul]
    ring
  | mul_X f j hf =>
    obtain ⟨d,hd,F,hF⟩ := hf
    exact ⟨d,hd,F * X j,by rw [map_mul,hF,map_X,mul_assoc]⟩

theorem mv_test (F : MvPolynomial ι S.source) (x : ι → S.source) :
    eval (S.reduce ∘ x) (MvPolynomial.map S.reduce F) = 0 ↔
      ∀ᶠ i in U, eval (S.read i ∘ x) (MvPolynomial.map (S.read i) F) = 0 := by
  simp only [← map_eval,reduce_zero]

theorem zero_test (f : MvPolynomial ι S.ground) :
    ∃ F : MvPolynomial ι S.source, ∀ x : ι → S.source, eval (S.reduce ∘ x) f = 0 ↔
      ∀ᶠ i in U, eval (S.read i ∘ x) (MvPolynomial.map (S.read i) F) = 0 := by
  obtain ⟨d,hd,F,hF⟩ := polynomial f
  refine ⟨F,fun x => ?_⟩
  rw [← mv_test,hF,map_mul,eval_C,mul_eq_zero]
  simp only [hd,false_or]

end BoxMoments.Asymptotic.Scale
