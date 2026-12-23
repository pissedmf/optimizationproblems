module

public import BoxMoments.Birational.Denominators
public import BoxMoments.Birational.Projective

/-!
# Polynomial coordinates of the inverse map

A regular projective tuple on the chart gives fixed integral
polynomials on the original affine space. The equality of heights
is pointwise, including at integral tuples with nontrivial content.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Birational.Presentation

open Geometry

variable {R : Type} [CommRing R] {Y : FixedPair} {σ J : Type*}
  (P : Presentation R σ) {U : Chart Y R}

def Represents (f : R →+* ℚ) (z : σ → ℤ) := ∀ i, f (P.q (X i)) = z i

theorem evaluates {f : R →+* ℚ} {z : σ → ℤ} (h : P.Represents f z)
    (p : MvPolynomial σ ℤ) : f (P.poly p) = eval z p := by
  have he : f.comp P.poly = (Int.castRingHom ℚ).comp (eval z) := by
    apply ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,poly,map_C,eval_C,Int.coe_castRingHom]
      rw [map_intCast (C : ℚ →+* MvPolynomial σ ℚ),map_intCast,map_intCast]
    intro i
    simp only [RingHom.comp_apply,poly,map_X,eval_X]
    exact h i
  exact DFunLike.congr_fun he p

theorem read {f : U.Point} {z : σ → ℤ} (h : P.Represents f.val z)
    (p : MvPolynomial σ ℤ) : U.read f (P.image U p) = eval z p := by
  rw [image,RingHom.comp_apply,U.read_map,P.evaluates h]

variable [Fintype J]

theorem common (U : Chart Y R) (b : J → U.A) :
    ∃ (q : MvPolynomial σ ℤ) (p : J → MvPolynomial σ ℤ), IsUnit (P.image U q) ∧
      ∀ j, b j * P.image U q = P.image U (p j) := by
  classical
  choose a c hc ha using fun j => P.fraction U (b j)
  refine ⟨∏ j, c j,fun j => a j * ∏ i ∈ univ.erase j, c i,?_,?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr hc
  intro j
  rw [← mul_prod_erase _ _ (mem_univ j),map_mul,map_mul,← mul_assoc,ha]

theorem inverse [Nonempty J] (U : Chart Y R) (b : J → U.A)
    (hb : ∀ f : U.Point, ∃ j, U.read f (b j) ≠ 0) :
    ∃ p : J → MvPolynomial σ ℤ, ∀ (f : U.Point) (z : σ → ℤ), P.Represents f.val z →
      (∃ j, eval z (p j) ≠ 0) ∧
      Height.logHeight (fun j => U.read f (b j)) = Metrics.projective (fun j => eval z (p j)) := by
  obtain ⟨q,p,hq,hp⟩ := P.common U b
  refine ⟨p,fun f z hz => ?_⟩
  have hn := (hq.map (U.read f)).ne_zero
  have he (j) : (eval z (p j) : ℚ) = U.read f (P.image U q) * U.read f (b j) := by
    rw [← P.read hz,← hp,map_mul,mul_comm]
  have h : ∃ j, eval z (p j) ≠ 0 := by
    obtain ⟨i,hi⟩ := hb f
    exact ⟨i,fun h => mul_ne_zero hn hi ((he i).symm.trans (by rw [h,Int.cast_zero]))⟩
  refine ⟨h,?_⟩
  rw [← projective _ h,← Height.logHeight_smul_eq_logHeight _ hn]
  exact congrArg Height.logHeight (funext fun j => (he j).symm)

end BoxMoments.Birational.Presentation
