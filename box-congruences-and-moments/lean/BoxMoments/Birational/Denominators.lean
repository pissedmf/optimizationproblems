module

public import BoxMoments.Birational.Chart
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Integral representatives on a birational chart

First clear rational constants. Then multiply all homogeneous
coordinates by a single product of denominators, represented by
polynomials in the original affine coordinates.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Birational

open Geometry

variable {σ : Type*} {R : Type} [CommRing R] {Y : FixedPair}

def rational (P : MvPolynomial σ ℤ) := map (Int.castRingHom ℚ) P

theorem rational_mul (P Q : MvPolynomial σ ℤ) :
    rational (P*Q) = rational P * rational Q := _root_.map_mul _ _ _

theorem integral (p : MvPolynomial σ ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : MvPolynomial σ ℤ, rational q = p * (d : MvPolynomial σ ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,a.den_pos,C a.num,?_⟩
    rw [rational,map_C,Int.coe_castRingHom,← map_natCast C,← _root_.map_mul]
    congr 1
    exact (div_eq_iff (Nat.cast_ne_zero.mpr a.den_nz)).mp a.num_div_den
  | add p q hp hq =>
    obtain ⟨d,hd,u,hu⟩ := hp
    obtain ⟨e,he,v,hv⟩ := hq
    refine ⟨d*e,Nat.mul_pos hd he,u * e + v * d,?_⟩
    unfold rational at *
    rw [_root_.map_add,_root_.map_mul,_root_.map_mul,hu,hv,
      _root_.map_natCast,_root_.map_natCast,Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨d,hd,u,hu⟩ := hp
    refine ⟨d,hd,u*X i,?_⟩
    rw [rational_mul,hu,rational,map_X]
    ring

structure Presentation (R : Type) [CommRing R] (σ : Type*) where
  q : MvPolynomial σ ℚ →+* R
  onto : Function.Surjective q

namespace Presentation

variable (P : Presentation R σ)

def poly : MvPolynomial σ ℤ →+* R := P.q.comp (map (Int.castRingHom ℚ))

theorem lift (r : R) : ∃ d : ℕ, 0 < d ∧ ∃ q : MvPolynomial σ ℤ, P.poly q = r*d := by
  obtain ⟨p,rfl⟩ := P.onto r
  obtain ⟨d,hd,q,he⟩ := integral p
  exact ⟨d,hd,q,by
    change P.q (rational q) = _
    rw [he,_root_.map_mul,_root_.map_natCast]⟩

def image (U : Chart Y R) := (algebraMap R U.A).comp P.poly

theorem fraction (U : Chart Y R) (b : U.A) :
    ∃ p q : MvPolynomial σ ℤ, IsUnit (P.image U q) ∧ b * P.image U q = P.image U p := by
  obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj U.d b
  obtain ⟨d,hd,p,hp⟩ := P.lift r
  obtain ⟨e,he,q,hq⟩ := P.lift U.d
  have hn (l : ℕ) (hl : 0 < l) : IsUnit (l:U.A) := by
    rw [← _root_.map_natCast U.affine.constants]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hl.ne')).map _
  refine ⟨p*e^n,q^n*d,?_,?_⟩
  · simp only [image,_root_.map_mul,_root_.map_pow,_root_.map_natCast,
      RingHom.comp_apply,hq]
    exact (((IsLocalization.Away.algebraMap_isUnit U.d).mul (hn e he)).pow n).mul (hn d hd)
  simp only [image,_root_.map_mul,_root_.map_pow,_root_.map_natCast,
    RingHom.comp_apply,hp,hq,mul_pow,← hr]
  ring

end Presentation

end BoxMoments.Birational
