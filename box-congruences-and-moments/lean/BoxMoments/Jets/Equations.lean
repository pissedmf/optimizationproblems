module

public import BoxMoments.Jets.Series

/-!
# Specializing all equations of the moving tuple

An identity of power series gives one polynomial relation per
coefficient. At the boundary these relations are the equations of
a polynomial path for the specialized coefficients.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets

variable {k σ J ι : Type*} [Field k] [Fintype σ] {K : ℕ} {A : Rows k σ J ι}
    {S : Set (σ → k)} {y : Slots σ J ι K → k}

omit [Fintype σ] in
theorem specialize (h : Boundary weight (table A K '' S) y)
    (f : PowerSeries (Ring k σ J ι K))
    (hf : ∀ x ∈ S, ∀ t, readSeries (scale weight t (table A K x)) f = 0) :
    readSeries (join 0 y) f = 0 := by
  ext n
  rw [readSeries,PowerSeries.coeff_map,map_zero]
  apply h.relations
  rintro _ ⟨x,hx,rfl⟩ t
  rw [← PowerSeries.coeff_map,show PowerSeries.map (eval _) f = 0 from hf x hx t,map_zero]

theorem equation (h : Boundary weight (table A K '' S) y)
    (hz : ∀ x ∈ S, ∀ p i, A p i 0 x = 0)
    (a : σ → k) (p : J) (Q : MvPolynomial ι (PowerSeries k))
    (he : ∀ x ∈ S, eval (source A (a+x) p) Q = 0) :
    eval₂Hom (Polynomial.C.comp PowerSeries.constantCoeff) (Path.paths (path A a p y)) Q = 0 := by
  have ht : readSeries (join 0 y) (eval₂Hom lift (deform A K a p) Q) = 0 := by
    apply specialize h
    intro x hx t
    rw [map_eval₂Hom,read_lift,show scale weight t (table A K x) none = t from rfl]
    simp_rw [actual A K a x p _ (hz x hx p _) t]
    have hf := congrArg (PowerSeries.rescale t) (he x hx)
    change PowerSeries.rescale t (eval₂Hom (RingHom.id _) _ Q) = _ at hf
    rw [map_eval₂Hom,map_zero] at hf
    exact hf
  rw [map_eval₂Hom,read_lift,show join 0 y none = 0 from rfl,PowerSeries.rescale_zero] at ht
  simp_rw [at_infinity] at ht
  apply Polynomial.coe_injective k
  change Polynomial.coeToPowerSeries.ringHom
    (eval₂Hom (Polynomial.C.comp PowerSeries.constantCoeff) (Path.paths (path A a p y)) Q) =
    Polynomial.coeToPowerSeries.ringHom (0 : Polynomial k)
  have hc : Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.C.comp PowerSeries.constantCoeff) =
      (PowerSeries.C (R := k)).comp PowerSeries.constantCoeff :=
    RingHom.ext fun f => Polynomial.coe_C (PowerSeries.constantCoeff f)
  rw [map_eval₂Hom,map_zero,hc]
  exact ht

end BoxMoments.Jets
