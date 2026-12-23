module

public import BoxMoments.AdicTests.Form

/-!
# Coefficientwise equivalence after a change of parameters

Evaluation at an integral point is the constant-polynomial case.
The coefficient assertion also handles the high coefficients that
vanish on reduction.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.AdicTests

open Patch

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Pullback along a pair of integral polynomials. -/
def pull (R : Type*) [CommRing R] (P Q : ℤ[X]) :
    MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![P.map (Int.castRingHom R), Q.map (Int.castRingHom R)]

theorem pull_map (φ : R →+* S) (P Q : ℤ[X]) (G : MvPolynomial (Fin 2) R) :
    (pull R P Q G).map φ = pull S P Q (MvPolynomial.map φ G) := by
  have he : (mapRingHom φ).comp (pull R P Q) =
      (pull S P Q).comp (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [pull]
    · have hφ : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl <;>
        simp [pull,map_map,hφ]
  exact DFunLike.congr_fun he G

theorem pull_int (P Q : ℤ[X]) (G : Form) :
    pull ℤ P Q G = substitute P Q G := by
  have he : pull ℤ P Q = substitute P Q := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [pull]
    · have hφ : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl <;>
        simp [pull,hφ]
  exact DFunLike.congr_fun he G

def value (R : Type*) [CommRing R] (z : ℤ × ℤ) : MvPolynomial (Fin 2) R →+* R :=
  MvPolynomial.eval ![(z.1 : R), (z.2 : R)]

theorem pull_const (z : ℤ × ℤ) (G : MvPolynomial (Fin 2) R) :
    pull R (C z.1) (C z.2) G = C (value R z G) := by
  have he : pull R (C z.1) (C z.2) = C.comp (value R z) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [pull,value]
    · rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl <;>
        simp [pull,value]
  exact DFunLike.congr_fun he G

variable {p : ℕ} [Fact p.Prime] {G : Local p} {B : ℝ}

theorem Representative.identity (r : Representative G B) (P Q : ℤ[X]) :
    identityMod (p^r.e) r.H P Q ↔ ∀ i, ‖(pull ℚ_[p] P Q G).coeff i‖ ≤ B := by
  have hred := pull_map (Int.castRingHom (ZMod (p^r.e))) P Q r.H
  rw [pull_int,r.reduces,← pull_map] at hred
  have hlift := pull_map (algebraMap ℤ_[p] ℚ_[p]) P Q r.F
  rw [r.lifts,map_mul] at hlift
  rw [identity_iff]
  refine forall_congr' fun i => ?_
  have hc := congrArg (fun f : ℚ_[p][X] => f.coeff i) hlift
  have hC : pull ℚ_[p] P Q (MvPolynomial.C r.a) = C r.a := MvPolynomial.eval₂Hom_C _ _ _
  simp only [hC,coeff_C_mul,coeff_map] at hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,r.scale,← hc]
  have hr := congrArg (fun f : (ZMod (p^r.e))[X] => f.coeff i) hred
  simp only [coeff_map,Int.coe_castRingHom] at hr
  rw [hr]
  exact reduce_iff _ _

theorem Representative.point (r : Representative G B) (z : ℤ × ℤ) :
    satisfies (p^r.e) r.H z ↔ ‖value ℚ_[p] z G‖ ≤ B := by
  have h := r.identity (C z.1) (C z.2)
  have he : identityMod (p^r.e) r.H (C z.1) (C z.2) ↔ satisfies (p^r.e) r.H z := by
    rw [identityMod,satisfies,reduce,reduce,map_C,map_C,← map_substitute C,C_eq_zero]
    rfl
  rw [he,pull_const] at h
  rw [h]
  constructor
  · intro hall
    simpa using hall 0
  · intro hv i
    rcases eq_or_ne i 0 with rfl | hi
    · simpa
    · simpa [coeff_C,hi] using (norm_nonneg _).trans hv

end BoxMoments.AdicTests
