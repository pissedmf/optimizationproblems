module

public import BoxMoments.Relative.Realization
public import BoxMoments.LocalHeights.Counting

/-!
# Counting using the constructed models

The external fixed-pair hypothesis is applied only after constructing
all models. It is absent from the construction itself.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Geometry

variable {pairs : FixedPair → Prop} {ι : Type*} [DecidableEq ι]
    {d : ι → ℕ} {ε C : ℝ}

def Restrictions (pairs : FixedPair → Prop) (d : ι → ℕ) :=
  ∀ A : Finset ι, A.Nonempty → PartialGeometry pairs (keep A d)

theorem Restrictions.models (D : Restrictions pairs d) :
    LocalHeights.Restrictions pairs d :=
  fun A hA => (D A hA).models

theorem ranges (hv : ∀ X, pairs X → X.inequality) (D : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) : BoxMoments.Leading.StrictRanges d :=
  LocalHeights.ranges hv D.models hd

variable [Fintype ι] [Nonempty ι] {Λ : Finset (ι → ℕ)}

theorem leading (hv : ∀ X, pairs X → X.inequality) (D : Restrictions pairs d)
    (hd : ∀ j, 0 < d j) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ K, BoxMoments.Leading.Tiled d C ε K :=
  LocalHeights.leading hv D.models hd hc he

def Required (pairs : FixedPair → Prop) (Λ : Finset (ι → ℕ)) (ε : ℝ) :=
  PathInputs pairs Λ (Path.cutoff Λ ε)

theorem endpoint (hv : ∀ X, pairs X → X.inequality) (D : Required pairs Λ ε)
    (hΛ : Path.Window Λ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A B, Path.Short Λ (Path.cutoff Λ ε) ε A ∧ Path.Tiled Λ (Path.cutoff Λ ε) ε B :=
  LocalHeights.endpoint hv (PathInputs.models D) hΛ he he'

def Planes (pairs : FixedPair → Prop) :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Required pairs (Asymptotic.square d) ε

theorem Planes.models (D : Planes pairs) : PathGeometry.PlaneModels pairs :=
  fun d hd ε he he' => (PathInputs.models (D d hd ε he he')).realize

end BoxMoments.Relative
