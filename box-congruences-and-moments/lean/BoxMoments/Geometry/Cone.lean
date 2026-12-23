import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# From individual curves to simultaneous comparison

The geometric inputs are a closed convex pseudo-effective cone and
the approximation of dual classes by positive multiples of individual
curves on the chosen open. Strong separation then puts a convex
combination of the entire list in the cone.
-/

noncomputable section

open Finset

namespace BoxMoments.Geometry

/-- Finite numerical coordinates and the degrees of individual curves.
The approximation property is where cone duality and the density of
individual covering rays enter. -/
structure Numerical (I : Type*) where
  dim : ℕ
  cls : I → Fin dim → ℝ
  eff : Set (Fin dim → ℝ)
  convex : Convex ℝ eff
  closed : IsClosed eff
  zero : 0 ∈ eff
  scale : ∀ a : ℝ, 0 ≤ a → ∀ z ∈ eff, a • z ∈ eff
  ray : Set (I → ℝ)
  approach : ∀ f : (Fin dim → ℝ) →L[ℝ] ℝ, (∀ z ∈ eff, 0 ≤ f z) →
    ∀ δ : ℝ, 0 < δ → ∃ d ∈ ray, ∃ c : ℝ, 0 < c ∧ ∀ i, |c * d i - f (cls i)| < δ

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
    obtain ⟨d,hm,c,hp,he⟩ := N.approach f (N.dual hc) (-u) (neg_pos.mpr (hb.trans hv))
    apply h d hm
    intro i
    have hi := ha _ (subset_convexHull ℝ _ (Set.mem_range_self i))
    have hl := (abs_lt.mp (he i)).2
    exact neg_of_mul_neg_right (by linarith : c * d i < 0) hp.le
  obtain ⟨z,hz,he⟩ := Set.not_disjoint_iff.mp hh
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s,w,hw,hs,rfl⟩ := hz
  exact ⟨s,w,hw,hs,by rwa [affineCombination_eq_linear_combination s N.cls w hs] at he⟩

end Numerical

end BoxMoments.Geometry
