module

public import BoxMoments.MapSpaces.Affine

/-!
# Determining the map from its coordinates on the recovery chart

Separatedness gives injectivity of restriction to the generic point
of the source. The affine chart on the target admits rational inverse
formulas in the shared and site coordinates. Clearing their denominators
shows that the two groups of coordinates determine that restriction.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces

variable {k F σ : Type*} [Field k] [Field F] [Algebra k F] {A : Affine k}

structure Generic (A : Affine k) (X : A.Point → σ → F) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  coordinate : σ → R
  point : A.Point → R →ₐ[k] F
  separated : Function.Injective point
  reads : ∀ z i, point z (coordinate i) = X z i
  inverse : ∀ a : R, ∃ p q : MvPolynomial σ k,
    a * aeval coordinate q = aeval coordinate p ∧ ∀ z, point z (aeval coordinate q) ≠ 0

attribute [instance] Generic.ring Generic.alg

namespace Generic

variable {X : A.Point → σ → F} (G : Generic A X)

theorem polynomial (z : A.Point) (p : MvPolynomial σ k) :
    G.point z (aeval G.coordinate p) = aeval (X z) p := by
  have h : (G.point z).comp (aeval G.coordinate) = aeval (X z) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,G.reads]
  exact DFunLike.congr_fun h p

include G in
theorem determine : Function.Injective X := by
  intro z w h
  apply G.separated
  apply AlgHom.ext
  intro a
  obtain ⟨p,q,he,hq⟩ := G.inverse a
  have hp (u : A.Point) : G.point u a * aeval (X u) q = aeval (X u) p := by
    rw [← G.polynomial,← G.polynomial,← map_mul,he]
  apply mul_right_cancel₀ (show aeval (X w) q ≠ 0 by rw [← G.polynomial]; exact hq w)
  rw [hp,← h,hp]

end Generic

end BoxMoments.MapSpaces
