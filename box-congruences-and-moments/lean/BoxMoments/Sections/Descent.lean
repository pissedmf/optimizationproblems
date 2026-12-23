module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Complex.Basic

/-!
# Nonzero sections and change of scalars

For a finite affine cover the gluing equations for a line bundle
are the kernel of the difference of two restriction maps. A
nonzero solution after scalar extension implies a nonzero solution
over the ground field. Neither local section space has to be finite
dimensional.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace BoxMoments.Sections

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem descend (f : V →ₗ[K] W) {z : L ⊗[K] V} (hz : z ≠ 0)
    (he : f.baseChange L z = 0) : ∃ x : V, x ≠ 0 ∧ f x = 0 := by
  by_contra! h
  have hi : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    exact by_contra fun hn => h x hn (LinearMap.mem_ker.mp hx)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hi
  apply hz
  calc
    z = ((g.comp f).baseChange L) z := by rw [hg,LinearMap.baseChange_id]; rfl
    _ = 0 := by rw [LinearMap.baseChange_comp,LinearMap.comp_apply,he,map_zero]

structure Glue where
  U : Type
  T : Type
  [addU : AddCommGroup U]
  [modU : Module ℚ U]
  [addT : AddCommGroup T]
  [modT : Module ℚ T]
  fst : U →ₗ[ℚ] T
  snd : U →ₗ[ℚ] T

attribute [instance] Glue.addU Glue.modU Glue.addT Glue.modT

namespace Glue

variable (G : Glue)

def HasSection :=
  ∃ z : ℂ ⊗[ℚ] G.U, z ≠ 0 ∧ G.fst.baseChange ℂ z = G.snd.baseChange ℂ z

def Rational := {x : G.U // x ≠ 0 ∧ G.fst x = G.snd x}

theorem rational (h : G.HasSection) : Nonempty G.Rational := by
  obtain ⟨z,hz,he⟩ := h
  have ht : (G.fst-G.snd).baseChange ℂ z = 0 := by
    rw [LinearMap.baseChange_sub,LinearMap.sub_apply,he,sub_self]
  obtain ⟨x,hx,hh⟩ := descend _ hz ht
  exact ⟨⟨x,hx,sub_eq_zero.mp hh⟩⟩

end Glue

end BoxMoments.Sections
