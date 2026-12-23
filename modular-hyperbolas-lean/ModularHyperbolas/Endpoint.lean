module

public import ModularHyperbolas.Estimates
public import ModularHyperbolas.Partition

/-!
# Restoring the endpoint

Theorem `weighted_of_strict` proves the implication in Section 11 for the
local conditions of Theorem 1.3. Integer origins let us keep the polynomial
family unchanged throughout the partition. The specialization
`unit_of_weighted` applies the local computations for the unit equation.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ}

/-- Replace all coordinate exponents by one common upper bound. -/
private theorem weightedVolume_le_pow {d H : Fin n → ℕ} (hH : ∀ i, 0 < H i)
    {D : ℕ} (hD : ∀ i, d i ≤ D) : weightedVolume d H ≤ volume H ^ D := by
  unfold weightedVolume volume
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun i _ => Nat.pow_le_pow_right (hH i) (hD i))

/-- Above the cap, the factor `q^γ` arising from the partition uses at most
half of the allowed exponent of `M`. -/
private theorem absorb_partition_loss {M U q γ ε : ℝ} {D : ℕ}
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hε : γ * (4 * D) ≤ ε) (hbig : q ^ (1 - γ) < U) (hU : U ≤ M ^ D) :
    q ^ γ ≤ M ^ (ε / 2) := by
  have hq₀ := zero_le_one.trans hq
  have hM₀ := zero_le_one.trans hM
  calc
    q ^ γ ≤ q ^ ((1 - γ) * (2 * γ)) :=
      Real.rpow_le_rpow_of_exponent_le hq
        (by nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hγ'.le)])
    _ = (q ^ (1 - γ)) ^ (2 * γ) := Real.rpow_mul hq₀ _ _
    _ ≤ (M ^ D) ^ (2 * γ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq₀ _) (hbig.le.trans hU) (by positivity)
    _ = M ^ ((D : ℝ) * (2 * γ)) := (Real.rpow_natCast_mul hM₀ D _).symm
    _ ≤ M ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- The full weighted bound follows from the strict range, uniformly over
all local polynomial families and every translated subbox. -/
theorem weighted_of_strict {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (h : StrictBound d) :
    WeightedBound d := by
  intro ε hε
  let D : ℕ := (∑ i, d i) + 1
  have hD : ∀ i, d i ≤ D := fun i =>
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  let γ := min (1 / 4 : ℝ) (ε / (4 * D))
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ' : γ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hγε : γ * (4 * D) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C, hC, hs⟩ := h γ (ε / 2) hγ hγ' (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro q hq a H hH F S hS hloc
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
  have hM : 1 ≤ (volume H : ℝ) := by
    exact_mod_cast (show 1 ≤ volume H from Finset.prod_pos fun i _ => hH i)
  have hM₀ : 0 < (volume H : ℝ) := zero_lt_one.trans_le hM
  have hcap : 1 ≤ (q : ℝ) ^ (1 - γ) := Real.one_le_rpow hq₁ (by linarith)
  by_cases hsmall : (weightedVolume d H : ℝ) ≤ (q : ℝ) ^ (1 - γ)
  · calc
      _ ≤ C * (volume H : ℝ) ^ (ε / 2) := hs q hq a H hH F S hS hloc hsmall
      _ ≤ 3 * C * (volume H : ℝ) ^ ε :=
        mul_le_mul (le_mul_of_one_le_left hC.le (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hbig := lt_of_not_ge hsmall
  have hpart : (S.card : ℝ) ≤
      3 * ((weightedVolume d H : ℝ) / (q : ℝ) ^ (1 - γ)) * (C * (volume H : ℝ) ^ (ε / 2)) := by
    refine partition_bound hd hH hS hcap (by positivity) hbig ?_
    intro b K T hK hKH hT hTS hbound
    have hm : volume K ≤ volume H :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hKH i)
    refine (hs q hq b K hK F T hT (fun x hx => hloc x (hTS hx)) hbound).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm) (by positivity)) hC.le
  have hU : (weightedVolume d H : ℝ) ≤ (volume H : ℝ) ^ D := by
    exact_mod_cast weightedVolume_le_pow hH hD
  have hloss := absorb_partition_loss hM hq₁ hγ hγ' hγε hbig hU
  have hratio : (weightedVolume d H : ℝ) / q ≤ 1 + (weightedVolume d H : ℝ) / q :=
    le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ _ := hpart
    _ = 3 * C * ((volume H : ℝ) ^ (ε / 2) * (q : ℝ) ^ γ) *
        ((weightedVolume d H : ℝ) / q) := by
      rw [Real.rpow_sub hq₀, Real.rpow_one, div_div_eq_mul_div]
      ring
    _ ≤ 3 * C * ((volume H : ℝ) ^ (ε / 2) * (volume H : ℝ) ^ (ε / 2)) *
        (1 + (weightedVolume d H : ℝ) / q) := by
      gcongr
    _ = _ := by rw [← Real.rpow_add hM₀, add_halves]

/-- The unit product application in Theorem 1.1, using the constant degree
vector `1` in the weighted polynomial estimate. -/
theorem unit_of_weighted (hn : 0 < n) (h : WeightedBound (fun _ : Fin n => 1)) :
    UnitBound n := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro q hq a H hH c
  obtain ⟨F, hF⟩ := unit_local hn hq c
  have hsites : (↑(fibre a H c) : Set _) ⊆ box a H :=
    fun _ hx => (mem_fibre.mp hx).1
  simpa only [weightedVolume_one] using
    hbound q hq a H hH F (fibre a H c) hsites (fun x hx => hF x (mem_fibre.mp hx).2)

/-- Full unit-product bound from the strict-range local estimate. -/
theorem unit_of_strict (hn : 0 < n) (h : StrictBound (fun _ : Fin n => 1)) :
    UnitBound n :=
  unit_of_weighted hn (weighted_of_strict (fun _ => Nat.one_pos) h)

end ModularHyperbolas
