module

public import BoxMoments.Vojta.Canonical
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The closed set of boundary reductions is vertical

Take the closure of the given point in the proper counting model and
intersect it with the closure of the boundary. The image on the base is
closed by properness. It misses the generic point because the generic
fibre embeds topologically and a rational point is closed on that fibre.
Every specialization counted by the upstream Hit predicate lies over it.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta
open scoped nonZeroDivisors Classical

namespace BoxMoments.Vojta.Choices

local instance : NumberField ground := NumberField.of_module_finite ℚ ground

variable (B : Choices) (x : B.Point)

def closedSet : Set B.M.Y :=
  closure {B.M.j (x.val default)} ∩ closure (B.M.j '' (B.D.support : Set B.X))

def badBase : Set (PrimeSpectrum (integers B.M.S₀)) := B.M.model '' B.closedSet x

theorem closed : IsClosed (B.badBase x) := by
  let : IsProper B.M.model := B.M.proper
  exact B.M.model.isClosedMap _ (isClosed_closure.inter isClosed_closure)

theorem embed : Topology.IsEmbedding B.M.j := by
  have h : IsPreimmersion (spMap (integers B.M.S₀).val.toRingHom) :=
    IsPreimmersion.of_isLocalization (S := ℚ) (integers B.M.S₀)⁰
  let : IsPreimmersion B.M.j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) B.M.genericFibre.flip h
  exact B.M.j.isEmbedding

theorem rational_closed : IsClosed ({x.val default} : Set B.X) := by
  let : IsClosedImmersion x.val := isClosedImmersion_of_comp_eq_id B.π x.val x.property.1
  have h : Set.range x.val = {x.val default} := by
    ext y
    exact ⟨by rintro ⟨z,rfl⟩; exact congrArg x.val (Subsingleton.elim z default),
      fun h => ⟨default,(Set.mem_singleton_iff.mp h).symm⟩⟩
  rw [← h]
  exact x.val.isClosedEmbedding.isClosed_range

theorem vertical :
    spMap (integers B.M.S₀).val.toRingHom default ∉ B.badBase x := by
  rintro ⟨y,⟨hy,hD⟩,he⟩
  obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback B.M.genericFibre y default he
  have hh : B.M.j u = y := hu
  have e (T : Set B.X) (hT : IsClosed T) (h : y ∈ closure (B.M.j '' T)) : u ∈ T := by
    have h' := B.embed.closure_eq_preimage_closure_image T
    rw [hT.closure_eq] at h'
    rw [h']
    exact show B.M.j u ∈ closure (B.M.j '' T) from hh.symm ▸ h
  have hx : u = x.val default :=
    e _ (B.rational_closed x) (by rw [Set.image_singleton]; exact hy)
  have := e _ B.D.support.isClosed hD
  exact x.property.2 (hx ▸ this)

theorem contains {w : Primes ground} (hw : w ∈ B.hits x) :
    ∃ y : sp (dvr w) ⟶ sp (integers B.M.S₀), supp y ∈ B.badBase x := by
  obtain ⟨_,y,hy,h⟩ := hw
  refine ⟨y ≫ B.M.model, supp y, ⟨?_,h⟩,rfl⟩
  let t : sp ground := IsLocalRing.closedPoint ground
  have hx : y (spMap (dvr w).subtype t) = B.M.j (x.val default) := by
    rw [← Scheme.Hom.comp_apply,hy]
    exact congrArg (fun z => B.M.j (x.val z))
      (Subsingleton.elim (spMap (algebraMap ℚ ground) t) default)
  rw [← hx]
  exact specializes_iff_mem_closure.mp
    ((IsLocalRing.specializes_closedPoint _).map y.continuous)

end BoxMoments.Vojta.Choices
