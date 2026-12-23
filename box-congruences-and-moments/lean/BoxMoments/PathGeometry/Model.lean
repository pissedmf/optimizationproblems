module

public import BoxMoments.Deformations.ExactComparison
public import BoxMoments.Deformations.ClusterComparison
public import BoxMoments.PathGeometry.Gain
public import BoxMoments.PathGeometry.Equations
public import BoxMoments.Geometry.Diagonal

/-!
# Geometric realization assumptions for the two path comparisons

No counting result or modulus occurs among the hypotheses. A model
must handle arbitrary integral tuples in the indicated opens. All
constants except the height cost of the shared base may depend on the
number of copies of the support.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.PathGeometry

open Geometry Cluster Systems Asymptotic Support

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {pairs : Datum → Prop} {r : ℕ} {S : Scale}

def empty (ι : Type*) : Tests ι Empty Empty where
  b := Empty.elim
  unit := fun i => i.elim

def correction (ι : Type*) [Fintype ι] (K r : ℕ) : ℝ :=
  1 + r * (Fintype.card ι : ℝ) * rate K

structure Congruence (K : ℕ) (ρ : ℝ) (H : Heights pairs (Option (Labels Λ r)))
    (y : H.Y.Point) (M p : ℕ) (x : Fin r → ι → ℤ) (c : Entries Λ → ℤ) (C₀ A B : ℝ) where
  diag : Diagonal H.Y y r M p C₀ A B (∑ j, hInt (c j))
  F : ℝ
  E : ℝ
  main : H.height y none ≤ diag.canonical + 2 * diag.base + correction ι K r * F + B
  evaluation : ∀ j e, F ≤ hInt (evaluate Λ c e (x j)) + B
  precision : localHeight K x c ≤ E + B
  others : ∀ j : Labels Λ r, H.height y (some j) ≤
    (∑ k, (j.2.val k : ℝ) * hInt (x j.1 k)) - (1-ρ) * E + B

structure Equality (K : ℕ) (H : Heights pairs (Option Empty))
    (y : H.Y.Point) (M p : ℕ) (x : Fin r → ι → ℤ) (C₀ A B : ℝ) where
  diag : Diagonal H.Y y r M p C₀ A B (∑ _ : Empty, hInt 0)
  main : H.height y none ≤ diag.canonical + 2 * diag.base +
    (Fintype.card ι : ℝ)/K * (∑ j, ∑ k, hInt (x j k)) + B

structure Model (pairs : Datum → Prop) (V : Fibre S ι) (Λ : Finset (ι → ℕ))
    (hz : (0 : ι → ℕ) ∈ Λ) (K N : ℕ) (ρ : ℝ) (r : ℕ) (C₀ : ℝ) where
  H : Heights pairs (Option (Labels Λ r))
  movement : Deformations.ClusterReductions Λ K N ρ r H.num
  A : ℝ
  positive : 1 ≤ A
  lift : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) →
    ∃ (W : Opens V (Fin r) (Entries Λ)) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (tests Λ hz) i p x c →
        HasSize (S.N i) (Path.complexity Λ + 1) x c →
        ∃ y, O y ∧ Nonempty (Congruence K ρ H y (S.N i) p x c C₀ A B)

structure IdentityModel (pairs : Datum → Prop) (V : Fibre S ι) (K r : ℕ) (C₀ : ℝ) where
  H : Heights pairs (Option Empty)
  movement : Deformations.ExactReductions ι K r H.num
  A : ℝ
  positive : 1 ≤ A
  lift : ∀ O : H.Y.Point → Prop, (∀ᶠ y in H.Y.generic, O y) →
    ∃ (W : Opens V (Fin r) Empty) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (empty ι) i p x c → HasSize (S.N i) 1 x c →
        ∃ y, O y ∧ Nonempty (Equality K H y (S.N i) p x C₀ A B)

structure Models (pairs : Datum → Prop) (Λ : Finset (ι → ℕ)) (K : ℕ) : Prop where
  congruences : ∀ (S : Scale) (V : Fibre S ι) (hz : (0 : ι → ℕ) ∈ Λ)
    (ρ : ℚ), 0 < ρ → ρ < 1/2 → ∀ N, Nonempty (Precision Λ K ρ N) →
      ∃ C₀ : ℝ, ∀ r : ℕ, 3 ≤ r → Nonempty (Model pairs V Λ hz K N ρ r C₀)
  identities : ∀ (S : Scale) (V : Fibre S ι), Free V K →
    ∃ C₀ : ℝ, ∀ r : ℕ, 3 ≤ r → Nonempty (IdentityModel pairs V K r C₀)

end BoxMoments.PathGeometry
