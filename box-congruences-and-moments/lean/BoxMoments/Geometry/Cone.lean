module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# From individual curves to simultaneous comparison

The geometric inputs are a closed convex pseudo-effective cone and
the passage from strict separation to one individual curve on the
chosen open. Strong separation then puts a convex
combination of the entire list in the cone.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Geometry

/-- Finite numerical coordinates and the degrees of individual curves.
The witness property is obtained by density in `Sections.Cone` or
from volume and intersection theory in `Positivity.Comparison`. -/
structure Numerical (I : Type*) where
  dim : ℕ
  cls : I → Fin dim → ℝ
  eff : Set (Fin dim → ℝ)
  convex : Convex ℝ eff
  closed : IsClosed eff
  zero : 0 ∈ eff
  scale : ∀ a : ℝ, 0 ≤ a → ∀ z ∈ eff, a • z ∈ eff
  ray : Set (I → ℝ)
  witness : ∀ f : (Fin dim → ℝ) →L[ℝ] ℝ, (∀ z ∈ eff, 0 ≤ f z) →
    ∀ u : ℝ, u < 0 → (∀ z ∈ convexHull ℝ (Set.range cls), f z < u) →
    ∃ d ∈ ray, ∀ i, d i < 0

namespace Numerical

variable {I : Type*} (N : Numerical I)

def Meets : Prop := ∃ (s : Finset I) (w : I → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
  ∑ i ∈ s, w i = 1 ∧ (∑ i ∈ s, w i • N.cls i) ∈ N.eff

/-- A linear functional bounded below on the cone belongs to its dual. -/
theorem dual {f : (Fin N.dim → ℝ) →L[ℝ] ℝ} {v : ℝ} (h : ∀ z ∈ N.eff, v < f z) :
    ∀ z ∈ N.eff, 0 ≤ f z := by
  have hv := h 0 N.zero
  rw [map_zero] at hv
  intro z hz
  by_contra! hn
  have hp := h _ (N.scale (v / f z) (div_nonneg_of_nonpos hv.le hn.le) z hz)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hp
  exact lt_irrefl _ hp

/-- Negativity on every class would be witnessed by a single curve. -/
theorem comparison [Finite I] (h : ∀ d ∈ N.ray, ¬∀ i, d i < 0) : N.Meets := by
  have hh : ¬Disjoint (convexHull ℝ (Set.range N.cls)) N.eff := by
    intro hd
    obtain ⟨f,u,v,ha,hb,hc⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull _ _) ((Set.finite_range N.cls).isCompact_convexHull ℝ)
      N.convex N.closed hd
    have hv := hc _ N.zero
    rw [map_zero] at hv
    obtain ⟨d,hm,he⟩ := N.witness f (N.dual hc) u (hb.trans hv) ha
    exact h d hm he
  obtain ⟨z,hz,he⟩ := Set.not_disjoint_iff.mp hh
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s,w,hw,hs,rfl⟩ := hz
  exact ⟨s,w,hw,hs,by rwa [affineCombination_eq_linear_combination s N.cls w hs] at he⟩

end Numerical

end BoxMoments.Geometry
