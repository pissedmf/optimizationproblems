module

public import BoxMoments.Geometry.Leading
public import BoxMoments.Geometry.Fixed
public import BoxMoments.Moments.Adelic

/-!
# Applications using the fixed-pair formulation

The class of admissible pairs specifies the boundary and arithmetic
height data. The geometric model input includes the movement, cone and
pullback hypotheses listed in Geometry/Model.lean.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Geometry

variable {pairs : FixedPair → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℕ} {ε C : ℝ}

omit [Fintype ι] in
theorem ranges (hv : ∀ X, pairs X → X.inequality)
    (hm : Restrictions (FixedPair.dataOf pairs) d)
    (hd : ∀ j, 0 < d j) : Leading.StrictRanges d :=
  leading_ranges ((FixedPair.truncated_iff _).mpr hv) hm hd

theorem leading [Nonempty ι] (hv : ∀ X, pairs X → X.inequality)
    (hm : Restrictions (FixedPair.dataOf pairs) d)
    (hd : ∀ j, 0 < d j) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ K, Leading.Tiled d C ε K :=
  Leading.tiled_endpoint hd (ranges hv hm hd) hc he

theorem arbitrary {n : ℕ} [NeZero n] (hv : ∀ X, pairs X → X.inequality)
    (hm : Restrictions (FixedPair.dataOf pairs) (fun _ : Fin n => 1)) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      mixed s (fun i => reciprocal (c i)) w ≤
        K * volume H ^ ε * Adelic.bestScale H c * weightMass s w :=
  Adelic.arbitrary_conductors (ranges hv hm (fun _ => Nat.one_pos)) he

end BoxMoments.Geometry
