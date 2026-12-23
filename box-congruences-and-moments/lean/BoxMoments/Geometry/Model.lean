module

public import BoxMoments.Geometry.Deformation
public import BoxMoments.Geometry.Precision

/-!
# Geometric inputs for the partial-coefficient argument

The model is for a fixed power of a fixed support. It must lift every
integral tuple meeting prescribed opens, with no density hypothesis on a
solution set and no prescribed modulus. It sees the actual integral
evaluations, including their full common content. Construction of the
model is an external geometric obligation.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

open Asymptotic Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
variable {pairs : Datum → Prop}

/-- Numerical pullback of the diagonal, log canonical and shared
parameter classes. The additive error may depend on the chosen open. -/
structure Diagonal (Y : Datum) (y : Y.Point) (r : ℕ) (M p : ℕ)
    (C₀ A B param : ℝ) where
  base : ℝ
  canonical : ℝ
  diagonal : ℝ
  count : Y.count y ≤ B
  ample : Y.ample y ≤ A * Real.log M + B
  parameters : base ≤ C₀ * Real.log M + param + B
  localHeight : Real.log p ≤ diagonal + B
  blowup : canonical + (r - 2 : ℝ) * diagonal ≤ Y.canonical y + B

/-- Height data for the partial coefficient list in Section 3. -/
structure Pullback (d : ι → ℕ) (H : Heights pairs (Option (Blocks ι r))) (y : H.Y.Point)
    (M p : ℕ) (x : Fin r → ι → ℤ) (c : Grid.rect d → ℤ) (C₀ A B : ℝ) where
  diag : Diagonal H.Y y r M p C₀ A B (∑ j, hInt (c j))
  F : ℝ
  E : Blocks ι r → ℝ
  main : H.height y none ≤ diag.canonical + 2 * diag.base + F + B
  evaluation : ∀ j, F ≤ hInt ((partials d).eval ∅ (x j) c) + B
  localHeight : ∀ j : Blocks ι r, gain (content d x c) ((partials d).eval j.2.val (x j.1) c) ≤ E j + B
  others : ∀ j : Blocks ι r, H.height y (some j) ≤
    (∑ k ∈ j.2.val, (d k : ℝ) * hInt (x j.1 k)) - E j + B

/-- The boundedness assumptions for rational inverse maps. -/
def HasSize {κ J : Type*} (M b : ℕ) (x : J → ι → ℤ) (c : κ → ℤ) :=
  (∀ j k, (x j k).natAbs ≤ M) ∧ (∀ k, (c k).natAbs ≤ M^b)

/-- Geometric realization for one power. The model includes the
comparison list, its lower height bound and the movement data.
The inequality (V) is imposed separately. -/
structure Model (pairs : Datum → Prop) {S : Scale} (V : Fibre S ι) (d : ι → ℕ)
    (b r : ℕ) (C₀ : ℝ) where
  H : Heights pairs (Option (Blocks ι r))
  movement : Moving d r H.num
  A : ℝ
  positive : 1 ≤ A
  lift : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) →
    ∃ (W : Opens V (Fin r) (Grid.rect d)) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (partials d) i p x c → HasSize (S.N i) b x c →
        ∃ y, O y ∧ Nonempty (Pullback d H y (S.N i) p x c C₀ A B)

/-- The shared base cost is independent of the number of copies.
All other model constants may depend on that number. -/
def Models (pairs : Datum → Prop) (d : ι → ℕ) : Prop :=
  ∀ (S : Scale) (V : Fibre S ι) (b : ℕ), ∃ C₀ : ℝ, ∀ r : ℕ, 3 ≤ r →
    Nonempty (Model pairs V d b r C₀)

end BoxMoments.Geometry
