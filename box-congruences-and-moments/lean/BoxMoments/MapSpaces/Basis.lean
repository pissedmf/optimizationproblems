module

public import BoxMoments.MapSpaces.Sampling
public import BoxMoments.Dimension.Coordinates

/-!
# Coordinates of the moving functions

For each coordinate we use the complete vector space of functions
with the given pole bound. Both the basis and the coordinate vector
of the distinguished map are constructed from the curve.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace BoxMoments.MapSpaces

open Poles Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {H : ι → α →₀ ℕ}

structure Frame (C : Curve k F α) (H : ι → α →₀ ℕ) where
  n : ι → ℕ
  basis : ∀ i, Module.Basis (Fin (n i)) k (sections C (H i))

def frame [Infinite α] (T : Uniformizers C) (H : ι → α →₀ ℕ) : Frame C H where
  n i := finrank k (sections C (H i))
  basis i := by
    letI := finite (H i) T
    exact Module.finBasis k _

namespace Frame

variable (W : Frame C H)

def b : BasisData W.n F := fun i j => W.basis i j

def coordinate (i : ι) : (Variables W.n → k) →ₗ[k] sections C (H i) :=
  (W.basis i).equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun j => LinearMap.proj ⟨i,j⟩))

theorem coord_apply (x : Variables W.n → k) (i : ι) :
    W.coordinate i x = (W.basis i).equivFun.symm (unpack x i) := rfl

theorem recombine (x : Poles.Vector W.n k) (i) :
    (W.coordinate i (pack x)).val = value W.b x i := by
  rw [W.coord_apply,Module.Basis.equivFun_symm_apply,Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,Algebra.smul_def,unpack,pack,value,b]

theorem independent (x : Poles.Vector W.n k) (i) (h : value W.b x i = 0) : x i = 0 := by
  apply (W.basis i).equivFun.symm.injective
  rw [map_zero]
  apply Subtype.ext
  exact (W.recombine x i).trans h

theorem bounded (x : Poles.Vector W.n k) (i) : C.bounded (H i) (value W.b x i) := by
  rw [← W.recombine]
  exact (W.coordinate i _).property

def vector (X : ι → F) : Poles.Vector W.n k := by
  classical
  exact fun i => if h : C.bounded (H i) (X i) then
    (W.basis i).equivFun ⟨X i,h⟩ else 0

theorem value_eq {X : ι → F} (h : ∀ i, C.bounded (H i) (X i)) (i) :
    value W.b (W.vector X) i = X i := by
  rw [← W.recombine,W.coord_apply]
  change ((W.basis i).equivFun.symm (W.vector X i)).val = _
  rw [vector,dite_eq_left (h i),LinearEquiv.symm_apply_apply]

theorem detects {x : Variables W.n → k} (hx : x ≠ 0) :
    ∃ i, W.coordinate i x ≠ 0 := by
  by_contra! h
  apply hx
  funext ⟨i,j⟩
  have he := h i
  rw [coord_apply,map_eq_zero_iff _ (W.basis i).equivFun.symm.injective] at he
  exact congrFun he j

end Frame

end BoxMoments.MapSpaces
