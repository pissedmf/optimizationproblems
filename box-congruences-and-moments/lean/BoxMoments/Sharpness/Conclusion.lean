module

public import BoxMoments.Sharpness.Factorial
public import BoxMoments.Arithmetic.Necessity
public import BoxMoments.Counting.Tiles

/-!
# Uniform necessity of all subset scales

One choice of intervals works for every subset and every choice of
frequencies. The bound includes nonempty supports so cannot be achieved
by vanishing weights. For a prime power the density is at least one half.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Sharpness

theorem many_units {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q H : ℕ, q ≠ 0 → 0 < H →
      ∃ a : ℤ, (units q a H).Nonempty ∧ (H : ℝ) ^ (1 - ε) ≤ C * (units q a H).card := by
  obtain ⟨B, hb⟩ := exists_nat_gt (Real.exp (4 / ε))
  refine ⟨2 ^ B, one_le_pow₀ (by norm_num), ?_⟩
  intro q H hq hH
  obtain ⟨a, ha⟩ := translate q H hq
  have h : (H : ℝ) ≤ (units q a H).card * (2 ^ B * (H : ℝ) ^ ε) :=
    ha.trans (mul_le_mul_of_nonneg_left (product_bound he B hb.le hH _ (fun _ =>
      Nat.prime_of_mem_primeFactors)) (Nat.cast_nonneg _))
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨a, ?_, ?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul] at h
    exact (not_lt_of_ge h) hp
  · rw [Real.rpow_sub hp, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    exact h.trans_eq (by ring)

theorem prime_power_half {p : ℕ} (hp : p.Prime) (k H : ℕ) :
    ∃ a : ℤ, H ≤ 2 * (units (p^k) a H).card := by
  obtain ⟨a,ha⟩ := translate (p^k) H (pow_ne_zero _ hp.ne_zero)
  have hc : product (p^k).primeFactors H ≤ 2 := by
    by_cases hk : k = 0
    · simp [product, hk]
    rw [Nat.primeFactors_pow p hk, Nat.Prime.primeFactors hp]
    rw [product, filter_singleton]
    split
    · rw [prod_singleton]
      exact (cost_bounds hp).2
    · simp
  have h := ha.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  rw [mul_comm] at h
  exact ⟨a, by exact_mod_cast h⟩

/-- A single shift vector works simultaneously in the whole family of
subset lower bounds, with an explicit exponent on the chosen volume. -/
theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n q : ℕ) [NeZero q] (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∃ b : Fin n → ℤ, let s := fun i => units q (b i) (H i)
        (∀ i, (s i).Nonempty) ∧ ∀ (c : Fin n → ZMod q) (J : Finset (Fin n)),
        (∏ i ∈ J, (H i : ℝ)) ^ (1 - ε) * weightMass s (fun _ _ => 1) ≤
          C ^ J.card * ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ) *
            mixed s (fun i => reciprocal (c i)) (fun _ _ => 1) := by
  obtain ⟨C,hC,h⟩ := many_units he
  refine ⟨C,hC,?_⟩
  intro n q _ H hH
  choose b hb hc using fun i => h q (H i) (NeZero.ne _) (hH i)
  let s := fun i => units q (b i) (H i)
  refine ⟨b, hb, ?_⟩
  intro c J
  have hJ := prod_le_prod₀ (s := J) (fun i _ =>
    Real.rpow_nonneg (Nat.cast_nonneg (H i)) (1-ε)) (fun i _ => hc i)
  rw [prod_rpow J _ (fun _ => Nat.cast_nonneg _), prod_mul_distrib, prod_const] at hJ
  have hM : 0 ≤ weightMass s (fun _ _ => 1) := prod_nonneg fun _ _ => mass_nonneg _ _
  have hN := reciprocal_lower s c (fun _ _ hx => (mem_units.mp hx).2) hb J
  exact (mul_le_mul_of_nonneg_right hJ hM).trans (by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN (pow_nonneg (zero_le_one.trans hC) _))

end BoxMoments.Sharpness
