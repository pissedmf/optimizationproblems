module

public import BoxMoments.Expansion.Jet

/-!
# Rescaling a pole-cleared polynomial

The integer a records how many powers of the local parameter were
used to clear the denominator. The same operations apply to each
variable, to a whole equation, and to a witness polynomial.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Expansion

open Scaling

variable {L : Type*} [Field L] {D : Scale L} {r b : ℝ} {t c : L} {a : ℕ}
  {w : PowerSeries L} {p : L[X]}

def dilate (t : L) : L[X] →+* L[X] := compRingHom (C t * X)

theorem dilate_C (t u : L) : dilate t (C u) = C u := C_comp

theorem dilate_X (t : L) : dilate t X = C t * X := X_comp

theorem dilate_eval (p : L[X]) (t c : L) : (dilate t p).eval c = p.eval (t*c) := by
  change (p.comp (C t * X)).eval c = _
  rw [eval_comp,eval_mul,eval_C,eval_X]

theorem dilate_coeff (p : L[X]) (t : L) (n : ℕ) :
    (dilate t p).coeff n = p.coeff n * t^n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial i u =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,dilate_C,dilate_X,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n
      rfl
    exact (zero_mul _).symm

def zoom (t : L) (a : ℕ) (p : L[X]) := C (t⁻¹ ^ a) * dilate t p

theorem zoom_coeff (t : L) (a : ℕ) (p : L[X]) (n : ℕ) :
    (zoom t a p).coeff n = t⁻¹ ^ a * (p.coeff n * t^n) := by
  rw [zoom,coeff_C_mul,dilate_coeff]

theorem zoom_eval (t c : L) (a : ℕ) (p : L[X]) :
    (zoom t a p).eval c = t⁻¹ ^ a * p.eval (t*c) := by
  rw [zoom,eval_mul,eval_C,dilate_eval]

theorem zoom_exact (ht : D.Exact t r) (a : ℕ) {n : ℕ} (hp : D.Exact (p.coeff n) b) :
    D.Exact ((zoom t a p).coeff n) (b + ((n:ℝ)-a)*r) := by
  rw [zoom_coeff,show b + ((n:ℝ)-a)*r = a*(-r) + (b+n*r) by ring]
  exact (ht.inv.pow _).mul (hp.mul (ht.pow _))

theorem zoom_high (ht : D.Exact t r) (a : ℕ) {n : ℕ} (hp : D.high (p.coeff n) b) :
    D.high ((zoom t a p).coeff n) (b + ((n:ℝ)-a)*r) := by
  rw [zoom_coeff,show b + ((n:ℝ)-a)*r = a*(-r) + (b+n*r) by ring]
  exact D.mul (ht.inv.pow _).high (D.mul hp (ht.pow _).high)

def interpret (w : PowerSeries L) (c t : L) (a : ℕ) (p : L[X]) :=
  thaw w c a (zoom t a p)

theorem interpret_eq (w : PowerSeries L) (c t : L) (a : ℕ) (p : L[X]) :
    interpret w c t a p =
      (w * PowerSeries.C t⁻¹)^a * (shift c (dilate t p)) := by
  rw [interpret,thaw,zoom,map_mul,shift_C,map_pow,mul_pow,mul_assoc]

theorem interpret_add (w : PowerSeries L) (c t : L) (a : ℕ) (p q : L[X]) :
    interpret w c t a (p+q) = interpret w c t a p + interpret w c t a q := by
  simp only [interpret_eq,map_add,mul_add]

theorem interpret_parameter (hw : shift c X * w = 1) (ht : t ≠ 0) :
    shift c (dilate t X) * (w * PowerSeries.C t⁻¹) = 1 := by
  rw [dilate_X,map_mul,shift_C,show ∀ x y z u : PowerSeries L, x*y*(z*u) = (y*z)*(x*u)
    from fun _ _ _ _ => by ring,hw,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]

theorem interpret_high {s : ℕ} (hw : D.series.high w 0) (hc : D.high c 0)
    (ht : D.Exact t r) (hl : 0 ≤ r)
    (hp : ∀ n, D.high (p.coeff n) b) (hz : ∀ n < s, p.coeff n = 0) :
    D.series.high (interpret w c t a p) (b + ((s:ℝ)-a)*r) := by
  refine thaw_high _ hw hc fun n => ?_
  by_cases h : n < s
  · rw [zoom_coeff,hz n h,zero_mul,mul_zero]
    exact D.zero _
  exact D.lower (zoom_high ht a (hp n))
    (by gcongr; exact not_lt.mp h)

end BoxMoments.Expansion
