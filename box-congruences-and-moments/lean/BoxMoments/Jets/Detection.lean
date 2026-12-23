module

public import BoxMoments.Jets.Curve

/-!
# How many marked points are enough?

The first K+1 Taylor coefficients distinguish sections as soon as the
number of points times K+1 exceeds every individual pole degree.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Jets.CurveData

open Poles Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] (D : CurveData k F α ι)
  {K : ℕ}

theorem detect (h : ∀ i, Curve.degree (D.B i) < D.m * (K+1)) :
    detects D.rows K := by
  intro x hx
  have he (i : ι) : D.sections x i = 0 := by
    by_contra hn
    have ht : (D.sections x i : F) ≠ 0 := fun e => hn (Subtype.ext e)
    rw [D.coe] at ht
    have hh (p : Fin D.m) : K+1 ≤
        D.curve.charge (D.B i) (value D.basis (unpack x) i) (D.q p) := by
      have hu := D.orders p (D.sections x i) (K+1) (fun e => hn (Subtype.ext e))
        (fun n hl => hx p i n (Nat.le_of_lt_succ hl))
      rw [D.coe] at hu
      exact Nat.cast_le (α := ℤ) |>.mp (hu.trans (D.curve.charge_ge _ _ _))
    have hl := (sum_le_sum (s := univ) (fun p _ => hh p)).trans
      (Curve.contacts (D.bounded (unpack x) i) ht D.q)
    apply (h i).not_ge
    simpa using hl
  funext s
  have hz := D.independent (unpack x) s.1 (by
    change value D.basis _ _ = 0
    rw [← D.coe,he]
    rfl)
  exact congrFun hz s.2

variable [Fintype ι]

def total := ∑ i, Curve.degree (D.B i)

def width := univ.sup (fun i => Curve.degree (D.B i))

theorem small {K : ℕ} (h : D.width < D.m * (K+1)) : detects D.rows K :=
  D.detect fun i => lt_of_le_of_lt (le_sup (f := fun j => Curve.degree (D.B j)) (mem_univ i)) h

theorem width_le : D.width ≤ D.total := by
  apply Finset.sup_le
  exact fun i hi => single_le_sum (f := fun j => Curve.degree (D.B j)) (fun _ _ => Nat.zero_le _) hi

theorem enough {K : ℕ} (hk : 0 < K) (hm : D.m = D.total / K + 1) :
    D.width < D.m * (K+1) := by
  rw [hm,mul_comm]
  exact D.width_le.trans_lt ((Nat.lt_mul_div_succ D.total hk).trans_le
    (Nat.mul_le_mul_right _ (Nat.le_succ K)))

end BoxMoments.Jets.CurveData
