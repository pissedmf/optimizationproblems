module

public import BoxMoments.Surface.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Why the clustered interpolation budget cannot be increased

For every positive enlargement the pole inequality and the failure
of the proposed dimension bound occur for all large b. The parameters
are chosen before considering the individual polynomials in the family.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter

namespace BoxMoments.Surface

theorem growth {τ δ : ℝ} (hτ : 0 < τ) (hd : δ < τ/32) :
    ∀ᶠ b : ℕ in atTop, 0 < b ∧
      let c := ⌊τ*b/2⌋₊
      (4:ℝ) * (b+c) < (1+τ) * (4*b) ∧
      4*δ*(4*b) + 4 < (Module.finrank ℂ (LinearMap.range (direction b c)) : ℝ) := by
  have h : 0 < τ/2-16*δ := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(τ/2-16*δ))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with b hb hb'
  refine ⟨hb',?_⟩
  have h1 := Nat.floor_le (by positivity : 0 ≤ τ*b/2)
  have h2 := Nat.lt_floor_add_one (τ*b/2)
  have h3 := (div_lt_iff₀ h).mp (hN.trans_le (Nat.cast_le.mpr hb))
  have h4 := mul_pos hτ (Nat.cast_pos.mpr hb')
  dsimp
  rw [rank,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem counterexample {τ δ : ℝ} (hτ : 0 < τ) (hd : δ < τ/32) :
    ∀ᶠ b : ℕ in atTop, ∃ c : ℕ, 0 < b ∧
      (4:ℝ) * (b+c) < (1+τ)*(4*b) ∧
      4*δ*(4*b) + 4 < (Module.finrank ℂ (LinearMap.range (direction b c)) : ℝ) ∧
      ∀ v : Fin (c+1) → ℂ, let P := family b (parameter v)
        P = family b 0 + direction b c v ∧ (∑ i, P i) = 0 ∧
        (∀ i, (P i).natDegree ≤ b+c) ∧ (∀ i, (P i).eval 0 = four (1:ℂ) 0 i) ∧
        X^(4*b) ∣ (∏ i, P i) + (1+X)^4 := by
  filter_upwards [growth hτ hd] with b hb
  exact ⟨_,hb.1,hb.2.1,hb.2.2,fun v => ⟨translated v _,sum_four _ _,
    budget hb.1 (parameter_degree v),initial hb.1 _,⟨_,contact _ _⟩⟩⟩

end BoxMoments.Surface
