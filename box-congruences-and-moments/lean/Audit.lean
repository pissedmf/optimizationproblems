import BoxMoments
import Lean.Util.CollectAxioms

/-!
# Independent statement checks and axiom audit

Run with lake env lean Audit.lean. This file is outside the library.
The last command enumerates the imported module data directly.
-/

open Finset BoxMoments

namespace Audit

/-- The prime-power result with both sides of the normalized moment expanded. -/
theorem power_check (n : ℕ) [NeZero n]
    (input : Leading.StrictRanges (fun _ : Fin n => 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p a q : ℕ) [NeZero q], p.Prime → q = p^a → 1 < q →
    ∀ (c : Fin n → ZMod q) (b : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (b i) (H i)) →
    (∑ u : ZMod q, ∏ i, ‖∑ x ∈ s i, w i x *
      ZMod.stdAddChar (c i * (x : ZMod q)⁻¹ * u)‖ ^ 2) / (q : ℝ) ≤
      K * (∏ i, (H i : ℝ)) ^ ε *
      univ.sup' univ_nonempty (fun J : Finset (Fin n) =>
        (∏ i ∈ J, (H i : ℝ)) / ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ)) *
      ∏ i, ∑ x ∈ s i, ‖w i x‖ ^ 2 := by
  obtain ⟨K, hk, h⟩ := reciprocal_prime_power input he
  refine ⟨K, hk, ?_⟩
  intro p a q inst hp heq hq c b H s w hh hs
  have ht := h p a q hp heq hq c b H s w hh hs
  rw [Sharp, mixed_eq] at ht
  exact ht

/-- Modular hyperbolas as a count of actual integer tuples. -/
theorem hyperbola_check {n q : ℕ} {ε A : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (input : Path.Strict (Grid.rect (fun _ : Fin n => 1))
      (Path.cutoff (Grid.rect (fun _ : Fin n => 1)) ε) (ε / 2) (ε / 4) A)
    (hq : 1 < q) (c : ZMod q) (hc : IsUnit c) (b : Fin n → ℤ)
    (H : Fin n → ℕ) (hh : ∀ i, 0 < H i) :
    (({x ∈ Fintype.piFinset (fun i => (Ico (b i + 1) (b i + 1 + (H i : ℤ)) : Finset ℤ)) |
      (∏ i, ((x i : ℤ) : ZMod q)) = c}.card : ℕ) : ℝ) ≤
      (3 ^ n * (3 ^ n * A)) * (∏ i, (H i : ℝ)) ^ ε *
        max 1 ((∏ i, (H i : ℝ)) / (q : ℝ)) := by
  have ht := modular_hyperbola (products_of_paths (fun _ => Nat.one_pos)
    (Path.endpoint hε hε' input).2) hq hc b hh
  rw [Fintype.card_fin] at ht
  exact ht

end Audit

#print axioms Audit.power_check
#print axioms Audit.hyperbola_check

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for i in [:header.moduleNames.size] do
    let mod := header.moduleNames[i]!
    if (`BoxMoments).isPrefixOf mod then
      let mut count : Nat := 0
      for ci in header.moduleData[i]!.constants do
        if let .axiomInfo _ := ci then
          throwError "Unexpected axiom {ci.name} in {mod}"
        let deps ← collectAxioms ci.name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected dependency {dep} in {ci.name}"
        if ci.isTheorem && !ci.name.isInternal && !isPrivateName ci.name then
          count := count + 1
      total := total + count
      logInfo m!"AUDIT {mod} {count}"
  logInfo m!"TOTAL {total}"
