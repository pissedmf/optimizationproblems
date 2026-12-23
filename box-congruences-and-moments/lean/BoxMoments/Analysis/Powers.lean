module

public import BoxMoments.Arithmetic.Conductor
public import BoxMoments.Analysis.Partition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalities

/-!
# Higher moments and repeated intervals

Partitions of a repeated sum are recombined by the power mean inequality.
For independent lists an exact equal-exponent Hölder step is obtained
by normalizing the squared weights and applying arithmetic-geometric mean.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β : Type*} {q k : ℕ} [NeZero q]

/-- Normalized even moment of one function on the frequency space. -/
def evenMoment (k : ℕ) (f : ZMod q → ℂ) : ℝ := (∑ u, ‖f u‖ ^ (2*k)) / (q : ℝ)

theorem repeated_mixed (s : Finset α) (z : α → ZMod q) (w : α → ℂ) :
    mixed (fun _ : Fin k => s) (fun _ => z) (fun _ => w) = evenMoment k (wave s z w) := by
  simp [mixed_eq, evenMoment, prod_const, pow_mul]

theorem repeated_mass (s : Finset α) (w : α → ℂ) :
    weightMass (fun _ : Fin k => s) (fun _ => w) = mass s w ^ k := by
  simp [weightMass]

theorem evenMoment_reduce {r : ℕ} [NeZero r] (hr : r ∣ q)
    (s : Finset ℤ) (hu : ∀ x ∈ s, IsUnit (x : ZMod q)) (c : ZMod q) (w : ℤ → ℂ) :
    evenMoment k (wave s (reciprocal c) w) ≤
      evenMoment k (wave s (reciprocal (ZMod.castHom hr (ZMod r) c)) (absolute w)) := by
  rw [← repeated_mixed, ← repeated_mixed]
  exact reduce_mixed hr (fun _ => s) (fun _ => c) (fun _ => w) (fun _ => hu)

theorem evenMoment_unit (s : Finset ℤ) {c : ZMod q} (hc : IsUnit c) (w : ℤ → ℂ) :
    evenMoment k (wave s (reciprocal c) w) = evenMoment k (wave s (reciprocal (1 : ZMod q)) w) := by
  obtain ⟨c, rfl⟩ := hc
  unfold evenMoment
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft c) _ _ fun u => ?_
  have e : wave s (reciprocal (c : ZMod q)) w u =
      wave s (reciprocal (1 : ZMod q)) w ((c : ZMod q) * u) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [reciprocal, one_mul, mul_assoc, mul_left_comm]
  rw [e]
  rfl

theorem sum_powers_le (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hk : 0 < k) :
    ∑ i ∈ s, f i ^ k ≤ (∑ i ∈ s, f i) ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [pow_succ]
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i hi) (single_le_sum hf hi) _) (hf i hi)

theorem evenMoment_split [DecidableEq β] (hk : 0 < k) (s : Finset α) (l : α → β)
    (z : α → ZMod q) (w : α → ℂ) :
    evenMoment k (wave s z w) ≤ ((s.image l).card : ℝ) ^ (2*k-1) *
      ∑ b ∈ s.image l, evenMoment k (wave (fibre s l b) z w) := by
  unfold evenMoment
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := s.image l), mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
  rw [wave_split s l]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  have h := pow_sum_le_card_mul_sum_pow
    (s := s.image l) (f := fun b => ‖wave (fibre s l b) z w u‖) (fun _ _ => norm_nonneg _) (2*k-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at h

theorem evenMoment_combine [DecidableEq β] (hk : 0 < k) (s : Finset α) (l : α → β)
    (z : α → ZMod q) (w : α → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ b ∈ s.image l, evenMoment k (wave (fibre s l b) z w) ≤ B * mass (fibre s l b) w ^ k) :
    evenMoment k (wave s z w) ≤ ((s.image l).card : ℝ) ^ (2*k-1) * B * mass s w ^ k := by
  refine (evenMoment_split hk s l z w).trans ?_
  rw [mul_assoc, mass_split s l w]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_powers_le _ _ (fun _ _ => mass_nonneg _ _) hk) hb

theorem wave_of_mass_zero {s : Finset α} {w : α → ℂ} (hm : mass s w = 0)
    (z : α → ZMod q) (u : ZMod q) : wave s z w u = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s := s) (f := fun x => ‖w x‖^2) (fun _ _ => sq_nonneg _)).mp hm
  exact sum_eq_zero fun x hx => by rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (h x hx)), zero_mul]

theorem product_mean (hk : 0 < k) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ≤ (k : ℝ)⁻¹ * ∑ i, f i ^ k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by simp [hp.ne']
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (k : ℝ)⁻¹)
    (fun i => f i ^ k) (fun _ _ => by positivity) hw (fun i _ => pow_nonneg (hf i) _)
  have he (i : Fin k) : (f i ^ k) ^ (k : ℝ)⁻¹ = f i := by
    rw [← Real.rpow_natCast, Real.rpow_rpow_inv (hf i) hp.ne']
  simp only [he, ← mul_sum] at h
  exact h

/-- The product version for equal exponents, including zero input masses. -/
theorem mixed_of_even (hk : 0 < k) (s : Fin k → Finset α)
    (z : Fin k → α → ZMod q) (w : Fin k → α → ℂ) {B : ℝ}
    (h : ∀ i, evenMoment k (wave (s i) (z i) (w i)) ≤ B * mass (s i) (w i) ^ k) :
    mixed s z w ≤ B * weightMass s w := by
  rw [mixed_eq]
  by_cases hpos : ∀ i, 0 < mass (s i) (w i)
  · let f (i : Fin k) (u : ZMod q) := ‖wave (s i) (z i) (w i) u‖^2 / mass (s i) (w i)
    have hf (i : Fin k) (u : ZMod q) : 0 ≤ f i u := div_nonneg (sq_nonneg _) (hpos i).le
    have hi (i : Fin k) : (∑ u, f i u ^ k) / (q : ℝ) ≤ B := by
      simp only [f, div_pow, ← pow_mul, ← sum_div]
      rw [div_right_comm, div_le_iff₀ (pow_pos (hpos i) _)]
      exact h i
    have hw : 0 < weightMass s w := prod_pos fun i _ => hpos i
    rw [← div_le_iff₀ hw, div_right_comm, sum_div]
    simp_rw [weightMass, ← prod_div_distrib]
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ (∑ u, (k : ℝ)⁻¹ * ∑ i, f i u ^ k) / (q : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
          product_mean hk (fun i => f i u) (fun i => hf i u)) (by positivity)
      _ = (k : ℝ)⁻¹ * ∑ i, (∑ u, f i u ^ k) / (q : ℝ) := by
        rw [← mul_sum, sum_comm, mul_div_assoc, sum_div]
      _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, B :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) (by positivity)
      _ = B := by simp [hp.ne']
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hm := le_antisymm hi (mass_nonneg _ _)
    have hw : weightMass s w = 0 := prod_eq_zero (mem_univ i) hm
    have hz (u : ZMod q) : (∏ j, ‖wave (s j) (z j) (w j) u‖^2) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [wave_of_mass_zero hm])
    simp [hz, hw]

end BoxMoments
