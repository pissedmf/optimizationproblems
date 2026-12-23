module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Fourier energy on a finite list

The list is a finite set of indices. In particular there is no injectivity
condition on its map to the residue ring. This is needed for intervals longer
than a period. The positive character convention agrees with section 7.
-/

@[expose] public section

noncomputable section

open Finset ComplexConjugate

namespace BoxMoments

variable {α β : Type*} {q : ℕ} [NeZero q]

/-- Counting-measure squared norm. -/
def mass (s : Finset α) (w : α → ℂ) : ℝ := ∑ x ∈ s, ‖w x‖ ^ 2

/-- The indices of a given target, with repetitions of the phase retained. -/
def fibre [DecidableEq β] (s : Finset α) (z : α → β) (t : β) : Finset α :=
  s.filter (fun x => z x = t)

/-- Sum of weights on one fibre. -/
def profile [DecidableEq β] (s : Finset α) (z : α → β) (w : α → ℂ) (t : β) : ℂ :=
  ∑ x ∈ fibre s z t, w x

/-- The exponential sum with a positive additive character. -/
def wave (s : Finset α) (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) : ℂ :=
  ∑ x ∈ s, w x * ZMod.stdAddChar (z x * u)

/-- Average over all frequencies. -/
def meanSq (S : ZMod q → ℂ) : ℝ := (∑ u, ‖S u‖ ^ 2) / (q : ℝ)

theorem mass_nonneg (s : Finset α) (w : α → ℂ) : 0 ≤ mass s w :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem character_sum (x : ZMod q) :
    ∑ u : ZMod q, ZMod.stdAddChar (x * u) = if x = 0 then (q : ℂ) else 0 := by
  split_ifs with hx
  · simp [hx, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hx)

/-- Orthogonality, with arbitrary complex amplitudes left in the summands. -/
theorem character_cross (x y : ZMod q) (a b : ℂ) :
    ∑ u : ZMod q, (a * ZMod.stdAddChar (x * u)) * conj (b * ZMod.stdAddChar (y * u)) =
      if x = y then (q : ℂ) * (a * conj b) else 0 := by
  calc
    _ = a * conj b * ∑ u : ZMod q, ZMod.stdAddChar ((x - y) * u) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [map_mul (starRingEnd ℂ), sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by simp only [character_sum, sub_eq_zero]; split <;> ring

theorem parseval (g : ZMod q → ℂ) :
    ∑ u : ZMod q, ‖∑ t : ZMod q, g t * ZMod.stdAddChar (t * u)‖ ^ 2 =
      (q : ℝ) * mass univ g := by
  apply Complex.ofReal_injective
  simp only [mass, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.mul_conj', map_sum]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [character_cross, sum_ite_eq', mem_univ, ite_true]

theorem wave_profile (s : Finset α) (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) :
    wave s z w u = ∑ t : ZMod q, profile s z w t * ZMod.stdAddChar (t * u) := by
  unfold wave
  rw [← sum_fiberwise s z]
  refine sum_congr rfl fun t _ => ?_
  simp only [profile, fibre, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- Formula (7.1) for a single list, which may itself be a list of tuples. -/
theorem energy_identity (s : Finset α) (z : α → ZMod q) (w : α → ℂ) :
    meanSq (wave s z w) = mass univ (profile s z w) := by
  unfold meanSq
  simp_rw [wave_profile]
  rw [parseval, mul_div_cancel_left₀ _ (NeZero.ne (q : ℝ))]

theorem sum_norm_sq_le (s : Finset α) (w : α → ℂ) :
    ‖∑ x ∈ s, w x‖ ^ 2 ≤ (s.card : ℝ) * mass s w := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s w) 2).trans ?_
  simpa [mass] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖w x‖)

/-- A bound on the number of indices in each fibre controls every weighted profile. -/
theorem profile_bound [Fintype β] [DecidableEq β] (s : Finset α)
    (z : α → β) (w : α → ℂ) {B : ℝ}
    (h : ∀ t, ((fibre s z t).card : ℝ) ≤ B) :
    mass univ (profile s z w) ≤ B * mass s w := by
  calc
    _ ≤ ∑ t, B * mass (fibre s z t) w := by
      refine sum_le_sum fun t _ => ?_
      exact (sum_norm_sq_le _ w).trans (mul_le_mul_of_nonneg_right (h t) (mass_nonneg _ _))
    _ = _ := by
      rw [← mul_sum]
      simp only [mass, fibre, sum_fiberwise]

theorem wave_bound (s : Finset α) (z : α → ZMod q) (w : α → ℂ) {B : ℝ}
    (h : ∀ t, ((fibre s z t).card : ℝ) ≤ B) :
    meanSq (wave s z w) ≤ B * mass s w := by
  rw [energy_identity]
  exact profile_bound s z w h

end BoxMoments
