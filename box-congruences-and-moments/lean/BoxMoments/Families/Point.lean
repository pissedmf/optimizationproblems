module

public import BoxMoments.Families.Center

/-!
# Evaluation on the small diagonal

A point of the generic fibre and a tuple of free coefficients
determine a point of the total space annihilating the centre ideal.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families.Model

open Asymptotic Geometry Support LocalHeights

variable {ι κ : Type*} {S : Scale} {V : Fibre S ι} {P : Parameters S}
    {r : ℕ} (M : Model V P r κ)

def evaluate (z : Tuple V r κ) : M.R →+* S.ground :=
  RingHom.liftOfSurjective M.A.q M.A.onto ⟨read V P z,by
    intro f hf
    rw [M.kernel,mem] at hf
    exact RingHom.mem_ker.mpr (hf z)⟩

theorem evaluate_apply (z : Tuple V r κ) (f) : M.evaluate z (M.A.q f) = read V P z f :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem evaluate_integer (z : Tuple V r κ) (f) :
    M.evaluate z (M.A.poly f) =
      eval₂Hom (Int.castRingHom S.ground) (tuple P z.x z.c) f := by
  rw [Birational.Presentation.poly,RingHom.comp_apply,evaluate_apply,read,
    coe_eval₂Hom,eval₂_map]
  rw [show (algebraMap ℚ S.ground).comp (Int.castRingHom ℚ) =
    Int.castRingHom S.ground by exact Subsingleton.elim _ _]
  rfl

theorem center_le {x : ι → S.ground} (hx : x ∈ zeros V.ideal) (c : κ → S.ground) :
    M.center ≤ RingHom.ker (M.evaluate ⟨fun _ => x,c,fun _ => hx⟩) := by
  rw [center,Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  apply RingHom.mem_ker.mpr
  rw [difference,_root_.map_sub,evaluate_apply,evaluate_apply,read,eval₂Hom_X',eval₂Hom_X']
  exact sub_self _

end BoxMoments.Families.Model
