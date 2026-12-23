module

public import ModularHyperbolas.Counting
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Choose

/-!
# Prime moduli

Both conclusions of Corollary 1.4 follow from the uniform unit-fibre
estimate. The argument for the product set works in every dimension for
which that estimate holds.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ}

/-- For equal lengths below the critical power of a prime modulus, use
exponent `ε / n` in the bound for the volume. -/
theorem prime_equal_lengths (hn : 0 < n) (h : UnitBound n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ (a : Fin n → ℤ) (k : ℕ), 0 < k →
      (k : ℝ) < (p : ℝ) ^ (1 / (n : ℝ)) → ∀ c : (ZMod p)ˣ,
        ((fibre a (fun _ => k) c).card : ℝ) ≤ C * (k : ℝ) ^ ε := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C, hC, hbound⟩ := h (ε / n) (div_pos hε hn')
  refine ⟨C * 2, by positivity, ?_⟩
  intro p hp a k hk hkp c
  have hvol : (volume (fun _ : Fin n => k) : ℝ) = (k : ℝ) ^ n := by
    simp [volume]
  have hpow : (k : ℝ) ^ n < (p : ℝ) := by
    have hlt := pow_lt_pow_left₀ hkp (Nat.cast_nonneg k) hn.ne'
    rwa [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      div_mul_cancel₀ _ hn'.ne', Real.rpow_one] at hlt
  have hu := hbound p hp.two_le a (fun _ => k) (fun _ => hk) c
  rw [hvol, ← Real.rpow_natCast_mul (Nat.cast_nonneg k),
    mul_div_cancel₀ _ hn'.ne'] at hu
  calc
    _ ≤ _ := hu
    _ ≤ C * (k : ℝ) ^ ε * (1 + 1) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_one_of_le₀ hpow.le (Nat.cast_nonneg p)) _) (by positivity)
    _ = _ := by ring

/-- Residues represented as products of one element from each interval. -/
noncomputable def productSet (p : ℕ) (a : Fin n → ℤ) (H : Fin n → ℕ) : Finset (ZMod p) :=
  (sites a H).image (productMod p)

/-- If the intervals avoid zero modulo `p` and their volume is at most `p`,
the product set contains at least `c M^(1-ε)` residues for a uniform `c > 0`. -/
theorem prime_product_set (h : UnitBound n) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ), p.Prime →
      ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) → volume H ≤ p →
      (∀ i (t : ℤ), a i < t → t ≤ a i + H i → (t : ZMod p) ≠ 0) →
      c * (volume H : ℝ) ^ (1 - ε) ≤ ((productSet p a H).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨1 / (C * 2), by positivity, ?_⟩
  intro p hp a H hH hM hunit
  have : Fact p.Prime := ⟨hp⟩
  have hv : 0 < (volume H : ℝ) := by
    exact_mod_cast (show 0 < volume H from Finset.prod_pos fun i _ => hH i)
  have hcover : Set.MapsTo (productMod p) ↑(sites a H) ↑(productSet p a H) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  have hcard : (volume H : ℝ) ≤ ((productSet p a H).card : ℝ) * (C * (volume H : ℝ) ^ ε * 2) := by
    calc
      (volume H : ℝ) = ∑ r ∈ productSet p a H,
          (((sites a H).filter fun x => productMod p x = r).card : ℝ) := by
        rw [← card_sites a H, Finset.card_eq_sum_card_fiberwise hcover, Nat.cast_sum]
      _ ≤ ∑ _r ∈ productSet p a H, C * (volume H : ℝ) ^ ε * 2 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        have hx' := mem_sites.mp hx
        have hne : productMod p x ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => hunit i _ (hx' i).1 (hx' i).2
        refine (hbound p hp.two_le a H hH (Units.mk0 _ hne)).trans ?_
        have hdiv := div_le_one_of_le₀ (Nat.cast_le.mpr hM : (volume H : ℝ) ≤ p) (Nat.cast_nonneg p)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_add_one_eq_two] using add_le_add_right hdiv (1 : ℝ)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Real.rpow_sub hv, Real.rpow_one, one_div, inv_mul_eq_div,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact hcard.trans_eq (by ring)

open scoped Pointwise

/-- An interval of residues consists of `I.card` consecutive integers reduced
modulo `p`. In particular the interval may cross the end of a residue system. -/
def IsResidueInterval {p : ℕ} (I : Finset (ZMod p)) : Prop :=
  ∃ a : ℤ, I = (Finset.Ioc a (a + I.card)).image fun t : ℤ => (t : ZMod p)

/-- The three-interval assertion of Corollary 1.4 with pointwise multiplication
of finite sets. Here `I 0`, `I 1` and `I 2` are the intervals in the statement. -/
theorem prime_triple_product (h : UnitBound 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ), p.Prime → ∀ I : Fin 3 → Finset (ZMod p),
      (∀ i, IsResidueInterval (I i)) → (∀ i, (I i).Nonempty) → (∀ i, 0 ∉ I i) →
      (∏ i, (I i).card) ≤ p →
      c * ((∏ i, (I i).card : ℕ) : ℝ) ^ (1 - ε) ≤ ((I 0 * I 1 * I 2).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := prime_product_set h ε hε
  refine ⟨c, hc, ?_⟩
  intro p hp I hi hne hzero hM
  unfold IsResidueInterval at hi
  choose a ha using hi
  have hmem (i : Fin 3) (t : ℤ) (hl : a i < t) (hr : t ≤ a i + (I i).card) :
      (t : ZMod p) ∈ I i := by
    rw [ha i]
    exact Finset.mem_image_of_mem _ (Finset.mem_Ioc.mpr ⟨hl, hr⟩)
  have hu (i : Fin 3) (t : ℤ) (hl : a i < t) (hr : t ≤ a i + (I i).card) :
      (t : ZMod p) ≠ 0 := fun ht => hzero i (ht ▸ hmem i t hl hr)
  refine (hbound p hp a (fun i => (I i).card) (fun i => (hne i).card_pos) hM hu).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro r hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  have hxi (i : Fin 3) : (x i : ZMod p) ∈ I i :=
    hmem i _ (mem_sites.mp hx i).1 (mem_sites.mp hx i).2
  rw [productMod, Fin.prod_univ_three]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul (hxi 0) (hxi 1)) (hxi 2)

end ModularHyperbolas
