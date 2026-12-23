module

public import ModularHyperbolas.Counting
public import ModularHyperbolas.Local

/-!
# Uniform estimates for local polynomial systems

Both conditions quantify over all integer origins, all moduli, and all local
polynomial families after choosing the implied constant.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ}

/-- The strict-range estimate at the end of Section 10. -/
def StrictBound (d : Fin n → ℕ) : Prop :=
  ∀ γ δ : ℝ, 0 < γ → γ < 1 / 2 → 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∀ (F : ℕ → MvPolynomial (Fin n) ℤ) (S : Finset (Fin n → ℤ)),
        (↑S : Set _) ⊆ box a H → (∀ x ∈ S, LocalConditions q d F x) →
        (weightedVolume d H : ℝ) ≤ (q : ℝ) ^ (1 - γ) →
        (S.card : ℝ) ≤ C * (volume H : ℝ) ^ δ

/-- The conclusion of Theorem 1.3 for the fixed degree vector `d`. -/
def WeightedBound (d : Fin n → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∀ (F : ℕ → MvPolynomial (Fin n) ℤ) (S : Finset (Fin n → ℤ)),
        (↑S : Set _) ⊆ box a H → (∀ x ∈ S, LocalConditions q d F x) →
        (S.card : ℝ) ≤ C * (volume H : ℝ) ^ ε * (1 + (weightedVolume d H : ℝ) / q)

end ModularHyperbolas
