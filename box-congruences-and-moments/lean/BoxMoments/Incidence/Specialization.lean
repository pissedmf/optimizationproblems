module

public import BoxMoments.Incidence.Model
public import BoxMoments.Birational.Comparisons

/-!
# Specializing a smooth-centre resolution to the incidence equations

Test the universal ideal at the constant polynomial one. Read the smooth
residue classes using independent columns for the sites, and extend the
open test to the algebraic closure without introducing extra variables.
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter

namespace BoxMoments.Incidence

open Smooth Asymptotic Geometry Birational

variable {d n r : ℕ}

theorem nonzero_equation (i : Fin r) : Birational.rational (equations d r i) ≠ 0 := by
  have h := read_eqn (table d 1) (fun _ : Fin r => (0,0)) i
  rw [rebuild (by simp),map_one] at h
  intro he
  have hz : equations d r i = 0 :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (he.trans (map_zero _).symm)
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem enters_chart (p : ℕ) (z : Input d (n+1)) (h : through p 1 z.1 z.2) :
    enters (equations d (n+1)) p (coordinates z) := by
  obtain ⟨k,_,hk⟩ := h
  refine ⟨select d k,Incidence.smooth _ _,?_⟩
  rw [pow_one] at hk
  exact hk

theorem affine_map (a : MvPolynomial (Vars d r) ℚ) (z : Input d r) :
    affine (map (Rat.castHom Geo) a) z =
      (Rat.castHom Geo) (Space.specialize (coordinates z) a) := by
  rw [Space.specialize,map_eval,affine,value]
  congr 2
  funext j
  rcases j with j|⟨j,k⟩
  · simp [Smooth.coordinates,coordinates,coords]
  fin_cases k <;> simp [Smooth.coordinates,coordinates,coords,Smooth.point,pair]

variable {Y : FixedPair} (U : Space Y (Vars d r))

def domain := {z : Input d r | coordinates z ∈ U.domain}

def includePoint (z : domain U) : U.domain := ⟨coordinates z.val,z.property⟩

theorem dense_lifts (O : Y.datum.Point → Prop) (h : ∀ᶠ y in Y.datum.generic, O y) :
    ∃ P : MvPolynomial (Vars d r) Geo, P ≠ 0 ∧
      ∀ z, affine P z ≠ 0 → ∃ h : z ∈ domain U, O (U.lifted (includePoint U ⟨z,h⟩)) := by
  obtain ⟨a,ha,he⟩ := U.generic h
  refine ⟨map (Rat.castHom Geo) a,?_,fun z hz => ?_⟩
  · exact fun h => ha (MvPolynomial.map_injective _ Rat.cast_injective
      (h.trans (map_zero _).symm))
  rw [affine_map] at hz
  exact he (Space.specialize (coordinates z)) (fun h => hz (by rw [h,map_zero]))

end BoxMoments.Incidence
