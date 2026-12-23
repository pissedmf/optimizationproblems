module

public import BoxMoments.Support.Equations
public import BoxMoments.Support.Primes

/-!
# Working on the smooth chart

Any fixed principal open on the support costs less than a power of
the scale. We may absorb the modulus and other nonzero arithmetic
parameters into its value when selecting the prime.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι : Type*} [Fintype ι] {E T : Sites ι} {S : Scale} {h : Bounded S E} {t β : ℝ}

/-- Retain the sites of a principal open at full size. -/
theorem Stable.chart (ht : Stable S h.reading T t β) (hb : 0 ≤ β)
    (F : MvPolynomial ι S.source) (hf : MvPolynomial.map S.reduce F ∉ h.reading.relations T) :
    ∃ V, Within V T ∧ Many S (t+β) V ∧ ∀ᶠ i in U, ∀ z ∈ V i, eval z (specialize F i) ≠ 0 := by
  classical
  let P (i : ℕ) (z : ι → ℤ) := eval z (specialize F i) = 0
  rcases ht.many.partition P with hm|hm
  · let V := fun i => (T i).filter (P i)
    have hv : Within V T := Eventually.of_forall fun _ => filter_subset _ _
    apply False.elim
    apply hf
    rw [← ht.keep V hv (hm.weaken (le_add_of_nonneg_right hb))]
    exact (h.vanishes (hv.trans ht.subset) F).mpr
      (Eventually.of_forall fun _ _ hz => (mem_filter.mp hz).2)
  exact ⟨_,Eventually.of_forall fun _ => filter_subset _ _,hm,
    Eventually.of_forall fun _ _ hz => (mem_filter.mp hz).2⟩

theorem ceiling_comparison (S : Scale) {σ : ℝ} (hs : 0 < σ) :
    ∀ᶠ i in U, 1 < ⌈(S.N i : ℝ)^σ⌉₊ ∧
      (⌈(S.N i : ℝ)^σ⌉₊ : ℝ) ≤ 2 * (S.N i : ℝ)^σ := by
  filter_upwards [S.dominates hs 1] with i hi
  have h := Nat.le_ceil ((S.N i : ℝ)^σ)
  refine ⟨by exact_mod_cast hi.trans_le h,?_⟩
  have ht := Nat.ceil_lt_add_one (show 0 ≤ (S.N i : ℝ)^σ by positivity)
  linarith

theorem ceiling_power (S : Scale) {σ : ℝ} (hs : 0 < σ) (b : ℕ) :
    ∃ D : ℕ, ∀ i, S.N i ^ b ≤ ⌈(S.N i : ℝ)^σ⌉₊ ^ D := by
  obtain ⟨D,hD⟩ := exists_nat_gt ((b : ℝ)/σ)
  have h := (div_lt_iff₀ hs).mp hD
  refine ⟨D,fun i => ?_⟩
  have hi : 1 ≤ (S.N i : ℝ) := by exact_mod_cast (S.large i).trans' (by decide : 1 ≤ 2)
  have hh := Real.rpow_le_rpow_of_exponent_le hi (h.le.trans_eq (mul_comm _ _))
  rw [Real.rpow_natCast,Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hh
  exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) D)

theorem capacity (S : Scale) (hE : Many S (t+β) E) {σ : ℝ} (hs : 0 < σ)
    {u : ℝ} (hu : 0 < u) (hgap : (Fintype.card ι : ℝ) * σ + u < t+β) (C : ℕ) :
    ∀ᶠ i in U, 2 * (C * ⌈(S.N i : ℝ)^σ⌉₊) ^ Fintype.card ι *
      ⌈(S.N i : ℝ)^u⌉₊ ≤ (E i).card := by
  let n := Fintype.card ι
  filter_upwards [ceiling_comparison S hs,ceiling_comparison S hu,
    S.compare hgap (4 * (C * 2 : ℝ) ^ n),hE 1] with i hi hj he hf
  rw [Nat.cast_one,one_mul] at hf
  have ha : 2 * ((C : ℝ) * ⌈(S.N i : ℝ)^σ⌉₊) ^ n * ⌈(S.N i : ℝ)^u⌉₊ ≤ (E i).card := by
    calc
      _ ≤ 2 * ((C : ℝ) * (2 * (S.N i : ℝ)^σ)) ^ n * (2 * (S.N i : ℝ)^u) := by
        have := hi.2
        have := hj.2
        gcongr
      _ = 4 * (C * 2 : ℝ)^n * (S.N i : ℝ)^((n : ℝ)*σ + u) := by
        rw [Real.rpow_add (S.pos _),mul_comm (n : ℝ) σ,Real.rpow_mul_natCast (Nat.cast_nonneg _),
          ← mul_assoc (C : ℝ) 2,mul_pow]
        ring
      _ ≤ _ := he.le.trans hf.le
  exact_mod_cast ha

end BoxMoments.Support
