module

public import ModularHyperbolas.Center
public import ModularHyperbolas.Extraction
public import ModularHyperbolas.Estimates

/-!
# From a supported sequence to a uniform bound

The analytic reduction only needs to exclude sequences of power-sized
configurations admitting equations of one bounded degree. This module
makes the passage to uniform constants independent of the geometric argument.
-/

@[expose] public section

namespace ModularHyperbolas

open Filter

variable {n : ℕ} {d : Fin n → ℕ}

/-- The sequence formulation after Section 3. Both the polynomial and the
local data may vary with the index. -/
def NoLargeSupported (d : Fin n → ℕ) (γ : ℝ) : Prop :=
  ∀ (X : ℕ → StrictBox d γ), (∀ i, (X i).a = 0) →
    Tendsto (fun i => (X i).M) atTop atTop →
    ∀ δ : ℝ, 0 < δ → (∀ i, ((X i).M : ℝ) ^ δ ≤ ((X i).S.card : ℝ)) →
      ∀ b : ℕ, (∀ i, Support.HasEquation b (↑(X i).S : Set (Fin n → ℤ))) → False

/-- Extracting the uniform constant, including bounded volumes. -/
theorem strict_of_noLargeSupported (hd : ∀ i, 0 < d i)
    (hs : ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → Support.UniformSupport d γ)
    (he : ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → NoLargeSupported d γ) :
    StrictBound d := by
  intro γ δ hg hg' hδ
  suffices ∃ C : ℝ, 0 < C ∧ ∀ X : StrictBox d γ,
      (X.S.card : ℝ) ≤ C * (X.M : ℝ) ^ δ by
    obtain ⟨C, hc, h⟩ := this
    exact ⟨C, hc, fun q hq a H hH F S hin hloc hcap =>
      h ⟨q, hq, a, H, hH, F, S, hin, hloc, hcap⟩⟩
  by_contra hfail
  obtain ⟨X, hM, _, hsize⟩ := sequence_of_no_uniform_bound
    (fun X : StrictBox d γ => X.M) (fun X => X.q) (fun X => X.S.card)
    δ hδ StrictBox.one_le_M (fun X => X.M_le_q hd hg) StrictBox.card_le hfail
  obtain ⟨b, hb⟩ := hs γ hg hg'
  choose Y hzero _ hlen hcard using fun i => (X i).center
  have hvol : (fun i => (Y i).M) = (fun i => (X i).M) := by
    funext i
    simp only [StrictBox.M, hlen]
  have hy : Tendsto (fun i => (Y i).M) atTop atTop := hvol.symm ▸ hM
  apply he γ hg hg' Y hzero hy δ hδ _ b
  · exact fun i => hb _ (Y i).hq _ _ (Y i).hH _ _ (Y i).inside (Y i).local_at (Y i).cap
  · intro i
    simpa only [StrictBox.M, hlen, hcard] using hsize i

end ModularHyperbolas
