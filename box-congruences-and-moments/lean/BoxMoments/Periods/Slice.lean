module

public import BoxMoments.Patches.Line
public import BoxMoments.Periods.Projection

/-!
# A quadratic test in the lifted coordinate

The equation is divided by the projection modulus. Clearing
the remaining denominator costs precisely the absolute value
of the first component of the direction.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Patch Polynomial

structure Slice where
  constant : ℤ[X]
  linear : ℤ[X]
  quadratic : ℤ

namespace Slice

variable (W : Slice) (a : ℤ) (P : ℤ[X]) {R : Type*} [CommRing R] (f : ℤ[X] →+* R)

def form : Form :=
  (a:Form)*line W.constant + line W.linear * offset P + (W.quadratic:Form)*(offset P)^2

def gradient : Form :=
  line W.linear + ((2*W.quadratic:ℤ):Form)*offset P

def value (v : R) := f W.constant + f W.linear*v + (a:R)*W.quadratic*v^2

theorem apply (v : R) :
    substitute (f X) (f P+(a:R)*v) (W.form a P) = (a:R)*W.value a f v := by
  simp only [form,value,map_add,map_mul,map_pow,map_intCast,line_apply,offset_apply]
  ring

theorem grad_apply (x : R) :
    substitute (f X) x (W.gradient P) = f W.linear + 2*(W.quadratic:R)*(x-f P) := by
  rw [gradient,map_add,map_mul,map_intCast,Int.cast_mul,Int.cast_ofNat,line_apply,offset_apply]

theorem deriv : MvPolynomial.pderiv 1 (W.form a P) = W.gradient P := by
  simp only [form,gradient,Edge.form_cast,map_add,Derivation.leibniz,Derivation.leibniz_pow,
    line_deriv,offset_deriv,MvPolynomial.pderiv_C,smul_eq_mul,map_mul,map_ofNat]
  ring

theorem grad_deriv : MvPolynomial.pderiv 1 (W.gradient P) = ((2*W.quadratic:ℤ):Form) := by
  rw [gradient,map_add,line_deriv,Derivation.leibniz,offset_deriv,
    Edge.form_cast,MvPolynomial.pderiv_C]
  simp

theorem regular {p : ℕ} {z : ℤ × ℤ} (h : ¬satisfies p (W.gradient P) z) :
    RegularAt p (W.form a P) z := ⟨1, by rw [deriv]; exact h⟩

theorem grad_regular {p : ℕ} (h : (2:ZMod p)*W.quadratic ≠ 0) (z : ℤ × ℤ) :
    RegularAt p (W.gradient P) z := by
  refine ⟨1,?_⟩
  rw [grad_deriv,map_intCast,Int.cast_mul,Int.cast_ofNat]
  exact h

theorem cast_equiv (r : R) : ((a.natAbs:R) ∣ r) ↔ (a:R) ∣ r := by
  have h₁ := map_dvd (Int.castRingHom R) (Int.natAbs_dvd.mpr (dvd_refl a))
  have h₂ := map_dvd (Int.castRingHom R)
    (show a ∣ (a.natAbs:ℤ) from Int.natAbs_dvd.mp (dvd_refl _))
  simp only [map_natCast] at h₁ h₂
  exact ⟨h₂.trans,h₁.trans⟩

theorem divide [IsDomain R] [CharZero R] {h g m : ℕ} (hh : 0 < h) (ha : a ≠ 0)
    (he : h*g = m) {r v : R} (hr : r = (h:R)*W.value a f v) :
    (m:R) ∣ r ↔ (↑(a.natAbs*g):R) ∣ substitute (f X) (f P+(a:R)*v) (W.form a P) := by
  rw [hr,← he,Nat.cast_mul,mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hh.ne'),
    W.apply, show a.natAbs*g = ((a*(g:ℤ)).natAbs) by simp [Int.natAbs_mul],
    cast_equiv,Int.cast_mul,Int.cast_natCast,mul_dvd_mul_iff_left (Int.cast_ne_zero.mpr ha)]

structure Small (d : ℕ) : Prop where
  low : W.constant.natDegree ≤ 2*d
  high : W.linear.natDegree ≤ d

open MvPolynomial in
theorem degrees {d : ℕ} (hd : 1 ≤ d) (hp : P.natDegree ≤ d) (hw : W.Small d) :
    (W.form a P).totalDegree ≤ 2*d ∧ (W.gradient P).totalDegree ≤ d := by
  have h₁ := (line_degree W.constant).trans hw.low
  have h₂ := (line_degree W.linear).trans hw.high
  have h₃ := (offset_degree P).trans (max_le hd hp)
  have hm (b : ℤ) (U : Form) : ((b:Form)*U).totalDegree ≤ U.totalDegree :=
    (totalDegree_mul _ _).trans (by rw [Edge.form_cast,totalDegree_C,zero_add])
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((hm _ _).trans h₁) ((totalDegree_mul _ _).trans ?_))) ((hm _ _).trans
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 h₃)))),
    (totalDegree_add _ _).trans (max_le h₂ ((hm _ _).trans h₃))⟩
  omega

end Slice

end BoxMoments.Periods
