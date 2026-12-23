module

public import BoxMoments.Expansion.Clearing

/-!
# Survival of a witness at the frozen point

The lowest nonzero term of a polynomial with constant coefficients
is the unique term of least order at a nonzero argument of positive
order. This works in characteristic p, with no derivative calculation.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Expansion

open Scaling Systems

variable {L : Type*} [Field L] {D : Scale L} {p : L[X]} {r : ℝ} {y t c : L}
  {w : PowerSeries L} {a d : ℕ}

theorem first_term (hy : D.Exact y r) (hr : 0 < r)
    (hp : ∀ n, p.coeff n ≠ 0 → D.Exact (p.coeff n) 0)
    {h : ℕ} (hh : ∃ n ≤ h, p.coeff n ≠ 0) :
    ∃ n ≤ h, D.Exact (p.eval y) (n*r) := by
  obtain ⟨j,hj,hj'⟩ := hh
  have hjm := mem_support_iff.mpr hj'
  let h₀ : p.support.Nonempty := ⟨j,hjm⟩
  let n := p.support.min' h₀
  have hn : n ∈ p.support := min'_mem _ _
  refine ⟨n,(min'_le _ _ hjm).trans hj,?_⟩
  rw [eval_eq_sum,Polynomial.sum_def,← add_sum_erase _ _ hn]
  have he := (hp n (mem_support_iff.mp hn)).mul (hy.pow n)
  rw [zero_add] at he
  refine he.add_more (t := ((n+1:ℕ):ℝ)*r) (D.sum fun i hi => ?_) (by gcongr; omega)
  obtain ⟨hi',hi⟩ := mem_erase.mp hi
  have hl : n < i := lt_of_le_of_ne (min'_le _ _ hi) (Ne.symm hi')
  refine D.lower ((hp i (mem_support_iff.mp hi)).mul (hy.pow i)).high ?_
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hr.le

def freeze (w : PowerSeries L) (c t : L) (a : ℕ) (p : L[X]) :=
  PowerSeries.constantCoeff (interpret w c t a p)

theorem freeze_eq (w : PowerSeries L) (c t : L) (a : ℕ) (p : L[X]) :
    freeze w c t a p = (PowerSeries.constantCoeff w * t⁻¹)^a * p.eval (t*c) := by
  rw [freeze,interpret_eq,map_mul,map_pow,map_mul,PowerSeries.constantCoeff_C,constant_shift,
    dilate_eval]

theorem denominator (hw : shift c X * w = 1) (ht : t ≠ 0) :
    t*c * (PowerSeries.constantCoeff w * t⁻¹) = 1 := by
  have he := congrArg PowerSeries.constantCoeff hw
  rw [map_mul,constant_shift,eval_X,map_one] at he
  rw [show ∀ a b d e : L, a*b*(d*e) = b*d*(a*e) from fun _ _ _ _ => by ring,he,
    mul_inv_cancel₀ ht,mul_one]

variable {J : Type*} {B : MvPolynomial J ℤ} {Q : MvPolynomial (Option J) ℤ}

theorem frozen_eq (hb : Clears B d Q) (hw : shift c X * w = 1) (ht : t ≠ 0)
    (x : J → L[X]) (a : ℕ) :
    (withDen (X^a) x Q).eval (t*c) =
      (t*c)^(a*d) * atVars (freeze w c t a ∘ x) B := by
  let v := PowerSeries.constantCoeff w * t⁻¹
  have he : (t*c)^a * v^a = 1 := by rw [← mul_pow,denominator hw ht,one_pow]
  change evalRingHom (t*c) _ = _
  rw [map_withDen,map_pow,show evalRingHom (t*c) X = t*c from eval_X,pow_mul]
  have hh := hb.apply he (evalRingHom (t*c) ∘ x)
  have h₁ : (fun i => v^a * (evalRingHom (t*c) ∘ x) i) = freeze w c t a ∘ x := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,freeze_eq]
    rfl
  rw [h₁] at hh
  rw [← hh,← mul_assoc,← mul_pow,he,one_pow,one_mul]

theorem survives (hb : Clears B d Q) (hw : shift c X * w = 1)
    (ht : D.Exact t r) (hr : 0 < r) (hc : D.Exact c 0) (x : J → L[X])
    (hp : ∀ n, (withDen (X^a) x Q).coeff n ≠ 0 → D.Exact ((withDen (X^a) x Q).coeff n) 0)
    (hh : ∃ n ≤ a*d + a, (withDen (X^a) x Q).coeff n ≠ 0) :
    ∀ b, r*a < b → ¬D.high (atVars (freeze w c t a ∘ x) B) b := by
  have hy := ht.mul hc
  rw [add_zero] at hy
  obtain ⟨n,hn,he⟩ := first_term hy hr hp hh
  rw [frozen_eq hb hw ht.nz] at he
  intro b h₁ h₂
  have hl := he.bound (D.mul (hy.pow (a*d)).high h₂)
  have hh' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n:ℝ) ≤ _) hr.le
  rw [Nat.cast_add] at hh'
  linarith

end BoxMoments.Expansion
