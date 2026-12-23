module

public import BoxMoments.PathGeometry.Strict
public import BoxMoments.Geometry.Applications
public import BoxMoments.Counting.Products
public import BoxMoments.Moments.PrimeField
public import BoxMoments.Smooth.Conclusion

/-!
# Consequences of the path comparison on fixed projective pairs

The path estimate, product theorem and prime-field result here have
no counting inputs. The plane instances can also be used directly in
the parametrization of smooth congruences.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.PathGeometry

open Geometry

variable {pairs : FixedPair → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Λ : Finset (ι → ℕ)} {d : ι → ℕ} {ε : ℝ}

def Required (pairs : FixedPair → Prop) (Λ : Finset (ι → ℕ)) (ε : ℝ) :=
  Models (FixedPair.dataOf pairs) Λ (Path.cutoff Λ ε)

theorem ranges (hv : ∀ X, pairs X → X.inequality) (hm : Required pairs Λ ε)
    (hΛ : Path.Window Λ) (he : 0 < ε) :
    ∃ A, Path.Strict Λ (Path.cutoff Λ ε) (ε/2) (ε/4) A :=
  strict ((FixedPair.truncated_iff _).mpr hv) hm hΛ he

theorem endpoint (hv : ∀ X, pairs X → X.inequality) (hm : Required pairs Λ ε)
    (hΛ : Path.Window Λ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A B, Path.Short Λ (Path.cutoff Λ ε) ε A ∧ Path.Tiled Λ (Path.cutoff Λ ε) ε B := by
  obtain ⟨A,hA⟩ := ranges hv hm hΛ he
  exact ⟨_,_,Path.endpoint he he' hA⟩

theorem products (hv : ∀ X, pairs X → X.inequality) (hm : Required pairs (Grid.rect d) ε)
    (hd : ∀ i, 0 < d i) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A, 0 ≤ A ∧ ProductBound d ε A := by
  obtain ⟨_,A,_,hA⟩ := endpoint hv hm (Path.rect_window hd) he he'
  exact ⟨A,hA.nonneg,products_of_paths hd hA⟩

theorem prime_field (hv : ∀ X, pairs X → X.inequality) (hm : Required pairs (Grid.rect d) ε)
    (hd : ∀ i, 0 < d i) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f : Fraction.Data p d)
      (a : ι → ℤ) (H : ι → ℕ) (s : ι → Finset ℤ) (w : ι → ℤ → ℂ),
      (∀ i, s i ⊆ interval (a i) (H i)) → (∀ i, H i ≤ p) →
      (∀ i, ∀ x ∈ s i, (f.Q i).eval (x : ZMod p) = 0 → w i x = 0) →
      ∀ L, (∀ i, 1 ≤ L i) → (∀ i, L i ≤ sides H i) → budget d L univ ≤ p →
      (∑ u, ∏ i, ‖wave (s i) (f.eval i) (w i) u‖ ^ 2) ≤
        p * C * volume H ^ ε * weightMass s w * ∏ i, sides H i / L i := by
  obtain ⟨_,h⟩ := ranges hv hm (Path.rect_window hd) he
  exact Fraction.prime_field he he' h

def PlaneModels (pairs : FixedPair → Prop) :=
  ∀ D : ℕ, 0 < D → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Required pairs (Asymptotic.square D) ε

theorem plane (hv : ∀ X, pairs X → X.inequality) (hm : PlaneModels pairs) :
    Smooth.PlaneRanges :=
  fun D hd ε he he' => ranges hv (hm D hd ε he he') (Path.rect_window (fun _ => hd)) he

end BoxMoments.PathGeometry
