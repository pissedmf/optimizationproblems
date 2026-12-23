module

public import BoxMoments.Adelic.Global
public import BoxMoments.Counting.Endpoint

/-!
# The simultaneous mixed-moment bound

Every admissible system of local precision targets gives an estimate
with the specified lengths. Constants are independent of the modulus,
selected primes, local levels, shifts, lengths, coefficients and weights.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n q : ℕ} {P : Finset ℕ} {s : Fin n → Finset ℤ} {E : Finset (Fin n → ℤ)}
  {a D : ℕ → ℕ} {b : ℕ → Fin n → ℕ} {c : (p : ℕ) → Fin n → ZMod (p^a p)}
  {W : ℕ → Finset (Fin n) → ℕ} {L : Fin n → ℝ} {C R ε K : ℝ}
  {H : Fin n → ℕ} {u : Fin n → ℤ} {z : (Fin n → ℤ) → ZMod q}

theorem quotient_nonneg (H : Fin n → ℕ) (hl : ∀ i, 1 ≤ L i) :
    0 ≤ ∏ i, sides H i / L i :=
  prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hl i))

theorem volume_cast (H : Fin n → ℕ) : ((∏ i, H i : ℕ) : ℝ) = volume H := by
  simp [volume, vol, sides]

theorem Plan.energy [NeZero q] (t : ∀ J, Plan E P a c J L C R)
    (hp : ∀ p ∈ P, p.Prime) (hq : 1 < q) (hd : ∀ p ∈ P, p^(a p) ∣ q)
    (hz : ∀ x ∈ E, ∀ p, ∀ h : p ∈ P, part (c p) univ x =
      ZMod.castHom (hd p h) _ (z x))
    (hc : 0 ≤ C) (hs : E ⊆ box s) (he : E ⊆ sites u H) (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i)
    (h : Leading.Tiled (fun _ : Fin n => 1) (C * smallLoss (Fin n)) ε K)
    (w : Fin n → ℤ → ℂ) :
    mass univ (profile E z (tensor w)) ≤ R^(3 * Fintype.card (Finset (Fin n))) *
      (K * volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  let A := K * volume H ^ ε * ∏ i, sides H i / L i
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg h.nonneg (Real.rpow_nonneg (volume_nonneg _) _)) (quotient_nonneg H hl)
  have hB : 0 ≤ (2 : ℝ)^(allPrimes t).card * A := mul_nonneg (by positivity) hA
  refine (stratified_energy (γ := Codes t) s w z (code t) (codes t)
    E hs (code_mem t) hB ?_).trans ?_
  · intro r _
    exact ⟨lab t r, triangular t r, fun v _ y =>
      count_slice t hp hq hd hz hc he hl hh h r v y⟩
  have hm : 0 ≤ weightMass s w := by rw [← tensor_mass]; exact mass_nonneg _ _
  apply mul_le_mul_of_nonneg_right _ hm
  rw [← mul_assoc, mul_comm 3 _, pow_mul, pow_succ _ 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_codes t) 2)
      (all_cost t) (by positivity) (sq_nonneg _)) hA

/-- The uniform statement for a prescribed class of designs. -/
def EnergyBound (n : ℕ) (C ε K : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q] {P : Finset ℕ} {s : Fin n → Finset ℤ} {E : Finset (Fin n → ℤ)} {a D : ℕ → ℕ} {b : ℕ → Fin n → ℕ}
    {c : (p : ℕ) → Fin n → ZMod (p^a p)} {W : ℕ → Finset (Fin n) → ℕ}
    {L : Fin n → ℝ} {H : Fin n → ℕ} {u : Fin n → ℤ} {z : (Fin n → ℤ) → ZMod q},
    Design E P a c b D W (∏ i, H i) L C → 1 < q → ∀ hd : ∀ p ∈ P, p^(a p) ∣ q,
    (∀ x ∈ E, ∀ p, ∀ h : p ∈ P, part (c p) univ x = ZMod.castHom (hd p h) _ (z x)) →
    (∀ i, 0 < H i) → E ⊆ box s → E ⊆ sites u H → (∀ i, 1 ≤ L i) → (∀ i, L i ≤ sides H i) →
    ∀ w : Fin n → ℤ → ℂ, mass univ (profile E z (tensor w)) ≤
      K * volume H ^ ε * (∏ i, sides H i / L i) * weightMass s w

theorem energy_bound [NeZero n] (hc : 1 ≤ C)
    (hs : Leading.StrictRanges (fun _ : Fin n => 1)) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ EnergyBound n C ε K := by
  let m := 3 * Fintype.card (Finset (Fin n))
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m from Nat.mul_pos (by decide) Fintype.card_pos)
  let η := ε / 2 / (m : ℝ)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hr⟩ := Design.plan (n := n) hη
  have hc' : 1 ≤ C * smallLoss (Fin n) := one_le_mul_of_one_le_of_one_le hc smallLoss_ge_one
  obtain ⟨K, hk⟩ := Leading.tiled_endpoint (fun _ => Nat.one_pos) hs hc' (half_pos he)
  refine ⟨R^m * K, mul_nonneg (pow_nonneg (by linarith) m) hk.nonneg, ?_⟩
  intro q inst P s E a D b c W L H u z t hq hd hz hH hsub ht hl hh w
  have hM : 0 < ∏ i, H i := prod_pos fun i _ => hH i
  let plans (J : Finset (Fin n)) := Classical.choice (hr hM t J)
  have hv : 0 < volume H := zero_lt_one.trans_le (volume_ge_one hH)
  refine (Plan.energy plans t.prime hq hd hz (zero_le_one.trans hc) hsub ht hl hh hk w).trans ?_
  have heq : (volume H ^ η)^m * volume H ^ (ε / 2) = volume H ^ ε := by
    rw [← Real.rpow_mul_natCast hv.le, ← Real.rpow_add hv, show η * (m : ℝ) + ε / 2 = ε by
      unfold η; rw [div_mul_cancel₀ _ hm.ne', add_halves]]
  rw [volume_cast, mul_pow]
  change R^m * (volume H ^ η)^m * _ * _ ≤ _
  rw [← heq]
  exact le_of_eq (by ring)

end BoxMoments.Adelic
