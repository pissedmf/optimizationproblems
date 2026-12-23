module

public import BoxMoments.Incidence.Height
public import BoxMoments.PathGeometry.Applications

/-!
# Parametrization and moments with the geometric inputs exposed

The same class of fixed projective pairs is used for the incidence
construction, the path comparison and the partial-coefficient comparison.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Incidence

open Asymptotic Patch Geometry

variable {pairs : FixedPair → Prop} {d : ℕ} {γ α ε : ℝ}

def LeadingModels (pairs : FixedPair → Prop) (n : ℕ) :=
  Restrictions (FixedPair.dataOf pairs) (fun _ : Fin n => 1)

theorem rational (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : Models pairs d)
    (hg : 0 < γ) (ha : 0 < α) :
    ∃ C A N₀ : ℕ, ∀ B : Problem, N₀ ≤ B.N → B.Valid d γ → (B.N:ℝ)^α ≤ B.E.card →
      Found B.shifted C (B.N^A) ((B.N:ℝ)^(α/2)) :=
  Smooth.rational_parameters (PathGeometry.plane hv hp) (height hv hi) hg ha

theorem patches (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : Models pairs d) : IntegralSupply d :=
  Smooth.patches (PathGeometry.plane hv hp) (height hv hi)

theorem values {b c : ℕ} (hbc : b.Coprime c) (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : Models pairs (max b c)) : FewValues b c :=
  Smooth.values hbc (PathGeometry.plane hv hp) (height hv hi)

theorem two_lists (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : ∀ d, Models pairs d)
    (two : LeadingModels pairs 2) : Pairing.TwoLists :=
  Smooth.two_lists (PathGeometry.plane hv hp) (fun d => height hv (hi d))
    (ranges hv two (fun _ => Nat.one_pos))

theorem three_lists (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : ∀ d, Models pairs d)
    (two : LeadingModels pairs 2) (three : LeadingModels pairs 3) :
    Triples.ThreeLists Triples.loss :=
  Triples.three_lists (ranges hv three (fun _ => Nat.one_pos)) (two_lists hv hp hi two)

theorem widths (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : ∀ d, Models pairs d)
    (two : LeadingModels pairs 2) (three : LeadingModels pairs 3) (four : LeadingModels pairs 4)
    (he : 0 < ε) : ∃ A, 1 ≤ A ∧ Widths.Endpoint ε A :=
  Widths.endpoint (ranges hv three (fun _ => Nat.one_pos)) (ranges hv four (fun _ => Nat.one_pos))
    (two_lists hv hp hi two) he

end BoxMoments.Incidence
