module

public import BoxMoments.LocalHeights.Models
public import BoxMoments.PathGeometry.Applications

/-!
# The two counting estimates with local geometric data

There are no global height bounds among the model fields here. The
remaining geometric inputs are spelled out in the project proof map.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Geometry

variable {pairs : FixedPair → Prop} {ι : Type*} [DecidableEq ι]
    {d : ι → ℕ} {ε C : ℝ}

def Restrictions (pairs : FixedPair → Prop) (d : ι → ℕ) :=
  ∀ A : Finset ι, A.Nonempty → LeadingModels (FixedPair.dataOf pairs) (keep A d)

theorem Restrictions.realize (D : Restrictions pairs d) :
    Geometry.Restrictions (FixedPair.dataOf pairs) d :=
  fun A hA => (D A hA).realize

theorem ranges (hv : ∀ X, pairs X → X.inequality) (D : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) : BoxMoments.Leading.StrictRanges d :=
  Geometry.ranges hv D.realize hd

variable [Fintype ι] [Nonempty ι] {Λ : Finset (ι → ℕ)}

theorem leading (hv : ∀ X, pairs X → X.inequality) (D : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ K, BoxMoments.Leading.Tiled d C ε K :=
  Geometry.leading hv D.realize hd hc he

def Required (pairs : FixedPair → Prop) (Λ : Finset (ι → ℕ)) (ε : ℝ) :=
  PathModels (FixedPair.dataOf pairs) Λ (Path.cutoff Λ ε)

theorem endpoint (hv : ∀ X, pairs X → X.inequality) (D : Required pairs Λ ε)
    (hΛ : Path.Window Λ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A B, Path.Short Λ (Path.cutoff Λ ε) ε A ∧ Path.Tiled Λ (Path.cutoff Λ ε) ε B :=
  PathGeometry.endpoint hv (PathModels.realize D) hΛ he he'

def PlaneModels (pairs : FixedPair → Prop) :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Required pairs (Asymptotic.square d) ε

theorem PlaneModels.realize (D : PlaneModels pairs) : PathGeometry.PlaneModels pairs :=
  fun d hd ε he he' => (D d hd ε he he').realize

end BoxMoments.LocalHeights
