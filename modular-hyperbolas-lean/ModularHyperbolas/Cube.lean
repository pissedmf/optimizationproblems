module

public import ModularHyperbolas.Counting

/-!
# Prime powers and the balanced cube

Corollary 1.2 follows from the uniform estimate for unit fibres. The proof of
the first assertion uses the exact floor of the real power, for every prime.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ}

/-- On boxes of volume at most the modulus the second factor is at most two. -/
theorem small_volume (h : UnitBound n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ),
      (∀ i, 0 < H i) → volume H ≤ q → ∀ c : (ZMod q)ˣ,
        ((fibre a H c).card : ℝ) ≤ C * (volume H : ℝ) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * 2, by positivity, ?_⟩
  intro q hq a H hH hvol c
  have hdiv := div_le_one_of_le₀ (Nat.cast_le.mpr hvol) (Nat.cast_nonneg (α := ℝ) q)
  calc
    _ ≤ _ := hbound q hq a H hH c
    _ ≤ C * (volume H : ℝ) ^ ε * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (by positivity)
    _ = _ := by ring

/-- Corollary 1.2, second assertion. The constant is uniform in both
the prime and its exponent. -/
theorem prime_power_box (h : UnitBound 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p k : ℕ), p.Prime → 0 < k →
      ∀ (a : Fin 3 → ℤ) (H : Fin 3 → ℕ), (∀ i, 0 < H i) → volume H ≤ p ^ k →
        ∀ c : (ZMod (p ^ k))ˣ, ((fibre a H c).card : ℝ) ≤ C * (volume H : ℝ) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := small_volume h ε hε
  exact ⟨C, hC, fun p k hp hk => hbound (p ^ k) (Nat.one_lt_pow hk.ne' hp.one_lt)⟩

/-- The floor in the balanced cube ensures its volume is at most the modulus. -/
theorem cube_volume (p : ℕ) :
    volume (fun _ : Fin 3 => ⌊(p : ℝ) ^ (4 / 3 : ℝ)⌋₊) ≤ p ^ 4 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg p) (4 / 3 : ℝ))) 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
    show (4 / 3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast] at h
  simp only [volume, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast h

/-- Corollary 1.2, first assertion, using exponent `ε / 4` in the volume bound. -/
theorem balanced_cube (h : UnitBound 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime →
      ∀ (a : Fin 3 → ℤ) (c : (ZMod (p ^ 4))ˣ),
        ((fibre a (fun _ => ⌊(p : ℝ) ^ (4 / 3 : ℝ)⌋₊) c).card : ℝ) ≤ C * (p : ℝ) ^ ε := by
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨C, hC, hbound⟩ := prime_power_box h _ hδ
  refine ⟨C, hC, ?_⟩
  intro p hp a c
  have hp' : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp.one_lt.le
  have hH : 0 < ⌊(p : ℝ) ^ (4 / 3 : ℝ)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow hp' (by norm_num))
  refine (hbound p 4 hp (by decide) a _ (fun _ => hH) (cube_volume p) c).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) _)
    (Nat.cast_le.mpr (cube_volume p)) hδ.le
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
    show ↑(4 : ℕ) * (ε / 4) = ε by norm_num; ring] at hpow
  exact hpow

end ModularHyperbolas
