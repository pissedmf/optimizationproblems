module

public import BoxMoments.Geometry.Cone
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Convex.Cone.Basic

/-!
# Simultaneous approximation by one curve

The geometric inputs are the duality inclusion for the movable cone
and density of rays of single covering curves in it. The closed cones
are defined here as closures of conical hulls. The argument specializes
density to the entire finite list of comparisons at once.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace BoxMoments.Sections

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cone (T : Set E) := closure (PointedCone.hull ℝ T : Set E)

def rays (T : Set E) : Set E := {z | ∃ x ∈ T, ∃ c : ℝ, 0 < c ∧ z = c • x}

theorem mem_cone {T : Set E} {x : E} (hx : x ∈ T) : x ∈ cone T :=
  subset_closure (PointedCone.subset_hull hx)

theorem zero_cone (T : Set E) : (0:E) ∈ cone T :=
  subset_closure (Submodule.zero_mem (PointedCone.hull ℝ T))

theorem scale_cone (T : Set E) (r : ℝ) (hr : 0 ≤ r) (z : E) (hz : z ∈ cone T) :
    r • z ∈ cone T := by
  have h : Continuous (fun x : E => r • x) := continuous_const.smul continuous_id
  apply map_mem_closure h hz
  exact fun _ hx => (PointedCone.hull ℝ T).smul_mem hr hx

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev Dual (n : ℕ) := (Space n →L[ℝ] ℝ)

structure Classes (I : Type*) where
  dim : ℕ
  list : I → Space dim
  effective : Set (Space dim)
  covering : Set (Dual dim)
  duality : ∀ f : Dual dim, (∀ z ∈ effective, 0 ≤ f z) → f ∈ cone covering
  density : cone covering ⊆ closure (rays covering)

namespace Classes

variable {I : Type*} (D : Classes I)

def degrees (c : Dual D.dim) (i : I) := c (D.list i)

theorem approximate [Finite I] (f : Dual D.dim)
    (hf : ∀ z ∈ cone D.effective, 0 ≤ f z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c ∈ D.covering, ∃ r : ℝ, 0 < r ∧ ∀ i, |r * D.degrees c i - f (D.list i)| < δ := by
  have hc := D.density (D.duality f (fun z hz => hf z (mem_cone hz)))
  have hu : ∀ᶠ g : Dual D.dim in 𝓝 f, ∀ i, |g (D.list i) - f (D.list i)| < δ := by
    rw [Filter.eventually_all]
    intro i
    have h : Continuous (fun g : Dual D.dim => g (D.list i)) :=
      continuous_id.clm_apply continuous_const
    exact h.continuousAt.eventually (by
      filter_upwards [Metric.ball_mem_nhds (f (D.list i)) hδ] with x hx
      rwa [Metric.mem_ball,Real.dist_eq] at hx)
  obtain ⟨g,⟨c,hc,r,hr,rfl⟩,hg⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hu).exists
  exact ⟨c,hc,r,hr,hg⟩

def numerical [Finite I] : Numerical I where
  dim := D.dim
  cls := D.list
  eff := cone D.effective
  convex := (PointedCone.hull ℝ D.effective).convex.closure
  closed := isClosed_closure
  zero := zero_cone _
  scale := scale_cone _
  ray := D.degrees '' D.covering
  witness f hf u hu ha := by
    obtain ⟨c,hc,r,hr,h⟩ := D.approximate f hf (-u) (neg_pos.mpr hu)
    refine ⟨_,⟨c,hc,rfl⟩,fun i => ?_⟩
    have hi := ha _ (subset_convexHull ℝ _ (Set.mem_range_self i))
    have hl := (abs_lt.mp (h i)).2
    exact neg_of_mul_neg_right (by linarith : r * D.degrees c i < 0) hr.le

end Classes

end BoxMoments.Sections
