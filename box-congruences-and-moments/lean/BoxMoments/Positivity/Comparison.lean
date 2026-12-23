module

public import BoxMoments.Positivity.Separation
public import BoxMoments.Sections.Cone

/-!
# An alternative proof of the finite curve test

The relative applications use the published duality and density results
through `Sections.Classes.numerical`. Here the same comparison follows
from general volume and mixed intersection rules alone.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity.Data

open Sections Geometry Finset

variable {d : ℕ} {E : Set (V d)} {C : Set (Test d)} (P : Data (cone E) C)
    {I : Type*} [Finite I]

def numerical (Z : I → V d) : Numerical I where
  dim := d
  cls := Z
  eff := cone E
  convex := (PointedCone.hull ℝ E).convex.closure
  closed := isClosed_closure
  zero := zero_cone _
  scale := scale_cone _
  ray := (fun c : Test d => fun i => c (Z i)) '' C
  witness f hf _ hu ha := by
    obtain ⟨c,hc,h⟩ := P.separated Z f hf hu ha
    exact ⟨_,⟨c,hc,rfl⟩,h⟩

include P in
theorem comparison (Z : I → V d) (h : ∀ c ∈ C, ¬∀ i, c (Z i) < 0) :
    ∃ (s : Finset I) (w : I → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = 1 ∧ (∑ i ∈ s, w i • Z i) ∈ cone E := by
  apply (P.numerical Z).comparison
  rintro _ ⟨c,hc,rfl⟩
  exact h c hc

end BoxMoments.Positivity.Data
