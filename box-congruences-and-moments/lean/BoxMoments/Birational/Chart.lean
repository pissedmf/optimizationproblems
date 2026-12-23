module

public import BoxMoments.Birational.Affine
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Converting an exceptional set into one equation downstairs

Start with the isomorphic principal open of a birational model.
All denominators are powers of its fixed equation.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Birational

open Geometry

structure Chart (Y : FixedPair) (R : Type) [CommRing R] where
  d : R
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  [algebra : Algebra R A]
  [localization : IsLocalization.Away d A]
  affine : Affine Y A

attribute [instance] Chart.ring Chart.domain Chart.algebra Chart.localization

namespace Chart

variable {Y : FixedPair} {R : Type} [CommRing R] (U : Chart Y R)

abbrev Point := {f : R →+* ℚ // f U.d ≠ 0}

def read (f : U.Point) : U.A →+* ℚ := IsLocalization.Away.lift U.d (isUnit_iff_ne_zero.mpr f.property)

theorem read_map (f : U.Point) (a : R) : U.read f (algebraMap R U.A a) = f.val a :=
  IsLocalization.Away.lift_eq _ _ _

def point (f : U.Point) : Y.datum.Point := U.affine.point (U.read f)

theorem nonzero : U.d ≠ 0 := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := U.A) U.d
  exact fun he => h.ne_zero (by rw [he,map_zero])

theorem numerator (b : U.A) (hb : b ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ f : U.Point, f.val a ≠ 0 → U.read f b ≠ 0 := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj U.d b
  have hd := IsLocalization.Away.algebraMap_isUnit (S := U.A) U.d
  refine ⟨a,?_,fun f h h₀ => h ?_⟩
  · intro he
    rw [he,map_zero] at ha
    exact mul_ne_zero hb (pow_ne_zero n hd.ne_zero) ha
  rw [← U.read_map,← ha,map_mul,h₀,zero_mul]

theorem generic [IsDomain R] {O : Y.datum.Point → Prop}
    (hO : ∀ᶠ y in Y.datum.generic, O y) :
    ∃ a : R, a ≠ 0 ∧ ∀ f : R →+* ℚ, f a ≠ 0 → ∃ h : f U.d ≠ 0, O (U.point ⟨f,h⟩) := by
  obtain ⟨b,hb,h⟩ := U.affine.generic hO
  obtain ⟨a,ha,hu⟩ := U.numerator b hb
  refine ⟨U.d*a,mul_ne_zero U.nonzero ha,fun f hf => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hf
  exact ⟨hf.1,h _ (hu ⟨f,hf.1⟩ hf.2)⟩

end Chart

end BoxMoments.Birational
