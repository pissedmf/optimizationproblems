module

public import BoxMoments.Sections.Cone

/-!
# Closed effective cones and changes of model

For a continuous linear map of numerical spaces it suffices to check
the images of the generators of the cone. This applies to both pullback
and proper pushforward, including prime divisors that are contracted.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sections

variable {n m : ℕ} {I : Type*} {T : Set (Space n)} {S : Set (Space m)}

theorem add_cone {x y : Space n} (hx : x ∈ cone T) (hy : y ∈ cone T) : x+y ∈ cone T :=
  (PointedCone.hull ℝ T).topologicalClosure.add_mem hx hy

theorem sum_cone {s : Finset I} {f : I → Space n}
    (h : ∀ i ∈ s, f i ∈ cone T) : ∑ i ∈ s, f i ∈ cone T :=
  (PointedCone.hull ℝ T).topologicalClosure.sum_mem h

theorem map_cone (L : Space n →L[ℝ] Space m) (hL : Set.MapsTo L T (cone S)) :
    Set.MapsTo L (cone T) (cone S) := by
  have hi : Set.MapsTo L (PointedCone.hull ℝ T : Set (Space n)) (cone S) := by
    intro x hx
    obtain ⟨c,hc,hp,rfl⟩ := PointedCone.mem_hull_set.mp hx
    rw [Finsupp.sum,map_sum]
    refine sum_cone fun z hz => ?_
    rw [map_smul]
    exact scale_cone _ _ (hp z) _ (hL (hc hz))
  simpa only [cone,closure_closure] using hi.closure L.continuous

theorem compare_cone (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (L : Space n →L[ℝ] Space m) (hL : Set.MapsTo L T (cone S))
    (x : I → Space n) (y : I → Space m) (h : ∀ i, y i - L (x i) ∈ cone S)
    (hx : ∑ i ∈ s, w i • x i ∈ cone T) : ∑ i ∈ s, w i • y i ∈ cone S := by
  have h₁ := map_cone L hL hx
  rw [map_sum] at h₁
  have h₂ : ∑ i ∈ s, w i • (y i - L (x i)) ∈ cone S :=
    sum_cone fun i hi => scale_cone _ _ (hw i hi) _ (h i)
  simp only [map_smul] at h₁
  simp only [smul_sub,sum_sub_distrib] at h₂
  simpa only [sub_add_cancel] using add_cone h₂ h₁

end BoxMoments.Sections
