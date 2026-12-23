module

public import BoxMoments.Jets.Curve

/-!
# Equations over the function field cut out a closed set
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets.CurveData

open Poles Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] (D : CurveData k F α ι)

def eqn (j : Fin D.count) : MvPolynomial (Variables D.n) F :=
  eval₂Hom (C.comp D.R.val.toRingHom) (polynomial D.basis) (D.E j)

theorem evaluates (x : Variables D.n → k) (j : Fin D.count) :
    atPoint x (D.eqn j) = D.R.val (eval (D.sections x) (D.E j)) := by
  change _ = D.R.val.toRingHom (eval₂Hom (RingHom.id _) (D.sections x) (D.E j))
  rw [eqn,map_eval₂Hom,map_eval₂Hom]
  have he : (atPoint x).comp (C.comp D.R.val.toRingHom) =
      D.R.val.toRingHom.comp (RingHom.id _) := by
    apply RingHom.ext
    intro z
    simp [atPoint]
  have hh : (fun i => atPoint x (polynomial D.basis i)) =
      fun i => D.R.val.toRingHom (D.sections x i) := by
    funext i
    rw [Dimension.read,← D.coe]
    rfl
  rw [he,hh]

theorem closed {x : Variables D.n → k} (hx : x ∈ Dimension.closure D.locus) :
    x ∈ D.locus := by
  intro j
  have ht : atPoint x (D.eqn j) ∈ (⊥ : Submodule k F) := by
    apply Dimension.subspace hx
    intro t ht
    rw [D.evaluates,ht j,map_zero]
    exact Submodule.zero_mem _
  rw [Submodule.mem_bot,D.evaluates] at ht
  exact Subtype.ext ht

end BoxMoments.Jets.CurveData
