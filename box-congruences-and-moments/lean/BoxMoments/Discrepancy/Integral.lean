module

public import BoxMoments.Discrepancy.RankOne
public import Mathlib.Tactic.FieldSimp

/-!
# Clearing one local parameter from the determinant

The determinant lemma is applied in the fraction field. We exhibit
an element of the ground ring, so no completeness or characteristic
assumption is needed for the pole estimate.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace BoxMoments.Discrepancy

variable {R K I : Type*} [CommRing R] [Field K] [DecidableEq I] [Fintype I]
    (φ : R →+* K) (A : Matrix I I R) (u v : I → R) (t : R)

def polar : Matrix I I K :=
  A.map φ + vecMulVec (fun i => φ (u i) / φ t) (φ ∘ v)

theorem clear (ht : φ t ≠ 0) :
    φ t * (polar φ A u v t).det =
      φ (t * A.det + ∑ i, u i * (A.updateRow i v).det) := by
  rw [polar,det_rankOne,mul_add,Finset.mul_sum,map_add,map_mul,φ.map_det,map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [map_mul,φ.map_det]
  change _ = _ * ((A.updateRow i v).map φ).det
  rw [map_updateRow,← mul_assoc,mul_div_cancel₀ _ ht]

theorem regular (hu : ∀ i, u i = 0) :
    (polar φ A u v t).det = φ A.det := by
  simp [polar,det_rankOne,hu,φ.map_det]

end BoxMoments.Discrepancy
