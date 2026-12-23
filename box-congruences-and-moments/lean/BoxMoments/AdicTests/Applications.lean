module

public import BoxMoments.AdicTests.Family
public import BoxMoments.Incidence.Applications

/-!
# Integral patches with arbitrary local coefficients

The input bound is doubled to allow the original integral list and a
new list of local tests simultaneously. No size restriction is imposed
on the local coefficients or on the integer valuation thresholds.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.AdicTests

open Patch Geometry Incidence

variable {d : ℕ} {γ α : ℝ} {pairs : FixedPair → Prop}

def threshold {p : ℕ} [Fact p.Prime] (G : Local p) (k : ℤ) : Test p :=
  ⟨G,(p:ℝ)^(-k), zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _⟩

/-- Lemma 9.2 with real radii and arbitrary coefficients in ℚ_p. -/
def Supply (d : ℕ) :=
  ∀ γ α : ℝ, 0 < γ → 0 < α → ∃ D C N₀ : ℕ,
    ∀ (A : Problem) (L : Family), N₀ ≤ A.N → A.Valid d γ →
      Holds L A d → (A.N : ℝ)^α ≤ A.E.card →
        ∃ W : A.Piece D C, (A.N : ℝ)^(α/4) ≤ W.T.card ∧ Coefficientwise L A W

theorem of_integral (h : IntegralSupply (2*d)) : Supply d := by
  intro γ α hγ hα
  obtain ⟨D,C,N₀,hs⟩ := h γ α hγ hα
  refine ⟨D,C,N₀,fun A L hn ha hl hE => ?_⟩
  obtain ⟨W,hw⟩ := hs (extend L A) hn (valid L A ha hl) hE
  exact ⟨restrict L A W,hw,projected L A ha.large W⟩

theorem patches (hv : ∀ X, pairs X → X.inequality)
    (hp : PathGeometry.PlaneModels pairs) (hi : Models pairs (2*d)) : Supply d :=
  of_integral (Incidence.patches hv hp hi)

end BoxMoments.AdicTests
