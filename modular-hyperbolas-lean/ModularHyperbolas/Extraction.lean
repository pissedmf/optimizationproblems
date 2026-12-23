module

public import ModularHyperbolas.Counting
public import Mathlib.Tactic.Choose

/-!
# Sequences contradicting a uniform estimate

This is the first step of Section 11. The type `α` indexes admissible
configurations. The argument uses only the size inequalities for the site
count `N`, the volume `M` and the modulus `q`.
-/

@[expose] public section

namespace ModularHyperbolas

open Filter

/-- A failure of uniformity produces power-sized sets along a sequence
for which both the volume and modulus tend to infinity. -/
theorem sequence_of_no_uniform_bound {α : Type*} (M q N : α → ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hM : ∀ a, 1 ≤ M a) (hMq : ∀ a, M a ≤ q a)
    (hN : ∀ a, N a ≤ M a)
    (hfail : ¬∃ C : ℝ, 0 < C ∧ ∀ a, (N a : ℝ) ≤ C * (M a : ℝ) ^ δ) :
    ∃ f : ℕ → α, Tendsto (fun i => M (f i)) atTop atTop ∧
      Tendsto (fun i => q (f i)) atTop atTop ∧
      ∀ i, (M (f i) : ℝ) ^ δ ≤ (N (f i) : ℝ) := by
  push Not at hfail
  have hex (i : ℕ) : ∃ a, i ≤ M a ∧ (M a : ℝ) ^ δ ≤ N a := by
    obtain ⟨a, ha⟩ := hfail (i + 1) (by positivity)
    have hone := Real.one_le_rpow (show (1 : ℝ) ≤ M a by exact_mod_cast hM a) hδ.le
    have hlarge : (i : ℝ) ≤ (M a : ℝ) := by
      calc
        (i : ℝ) ≤ (i : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hone
        _ ≤ _ := ha.le
        _ ≤ (M a : ℝ) := Nat.cast_le.mpr (hN a)
    exact ⟨a, Nat.cast_le.mp hlarge,
      (le_mul_of_one_le_left (zero_le_one.trans hone) (by simp)).trans ha.le⟩
  choose f hmf hnf using hex
  exact ⟨f, tendsto_atTop_mono hmf tendsto_id,
    tendsto_atTop_mono (fun i => (hmf i).trans (hMq _)) tendsto_id, hnf⟩

end ModularHyperbolas
