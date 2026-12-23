module

public import BoxMoments.Dimension.Family

/-!
# Recovering coordinates from regular evaluations

On an affine chart a separating collection of scalar evaluations spans
the dual of a pole space. Each coefficient in a fixed basis therefore
has a polynomial representative. If the tuple determines the map on
the open, its fibres have at most one point there.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Deformations

open Dimension

variable {k I J : Type*} [Field k] {A : Family k} {σ : I → Type*}

def regular (A : Family k) (b : (Fin A.vars → k) → J → k) :
    Submodule k ((J → k) →ₗ[k] k) where
  carrier := {f | ∃ P : MvPolynomial (Fin A.vars) k, ∀ z ∈ A.locus, eval z P = f (b z)}
  zero_mem' := ⟨0,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun z hz => by rw [map_add,hp z hz,hq z hz]; rfl⟩
  smul_mem' := by
    rintro a f ⟨p,hp⟩
    exact ⟨C a * p,fun z hz => by rw [map_mul,eval_C,hp z hz]; rfl⟩

theorem coordinates [Fintype J] {b : (Fin A.vars → k) → J → k}
    (h : ∀ x : J → k, x ≠ 0 → ∃ f ∈ regular A b, f x ≠ 0) (j : J) :
    ∃ P : MvPolynomial (Fin A.vars) k, ∀ z ∈ A.locus, eval z P = b z j := by
  have he : Submodule.span k (regular A b : Set ((J → k) →ₗ[k] k)) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero h
  rw [Submodule.span_eq] at he
  have hm : (LinearMap.proj j : (J → k) →ₗ[k] k) ∈ regular A b := by
    rw [he]
    exact Submodule.mem_top
  exact hm

structure Recovery (A : Family k) (V : ∀ i, Set (σ i → k)) (a : ∀ i, σ i → k) where
  sites : (Fin A.vars → k) → ∀ i, σ i → k
  initial : sites A.origin = a
  image : ∀ z ∈ A.locus, ∀ i, sites z i ∈ V i
  separate : ∀ i, ∀ x : σ i → k, x ≠ 0 →
    ∃ f ∈ regular A (fun z => sites z i), f x ≠ 0
  determine : Set.InjOn sites A.locus

variable {V : ∀ i, Set (σ i → k)} {a : ∀ i, σ i → k} [∀ i, Fintype (σ i)]

theorem Recovery.project (D : Recovery A V a) : Nonempty (Projection A V a) := by
  choose P hP using fun i => coordinates (D.separate i)
  have he (z) (hz : z ∈ A.locus) : readAll (D := A) P z = D.sites z :=
    funext fun i => funext fun j => hP i j z hz
  refine ⟨⟨P,(he _ A.mem).trans D.initial,fun z hz i => ?_,fun b => ?_⟩⟩
  · rw [he z hz]
    exact D.image z hz i
  apply Set.Subsingleton.finite
  rintro x ⟨hx,h⟩ y ⟨hy,g⟩
  apply D.determine hx hy
  rw [← he x hx,← he y hy,h,g]

end BoxMoments.Deformations
