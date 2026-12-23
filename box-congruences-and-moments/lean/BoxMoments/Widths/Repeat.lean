module

public import BoxMoments.Widths.Loss

/-!
# Reduction to the selected modulus and absorption of all grouping costs
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {q k : ℕ} {A B ε : ℝ}

def RepeatAt (k : ℕ) (ε A : ℝ) : Prop :=
  ∀ q [NeZero q], ∀ a b : Input q, pairPower a b k 2 ≤ cost a b k 2 ε A

def LocalEstimate (k : ℕ) (ε A : ℝ) : Prop :=
  ∀ q [NeZero q], 1 < q → ∀ a b : Input q,
    pairPower a b k 2 ≤ loss q k * cost a b k 2 ε A

theorem cost_mono (a b : Input q) (k l : ℕ) (h : A ≤ B) :
    cost a b k l ε A ≤ cost a b k l ε B :=
  scale_mono (mul_nonneg (pow_nonneg (zero_le_one.trans a.length_one) _)
    (pow_nonneg (zero_le_one.trans b.length_one) _))
    (mul_nonneg (pow_nonneg a.square_nonneg _) (pow_nonneg b.square_nonneg _)) h

theorem one_value (a : Input 1) : a.value default ≤ a.length * a.square := by
  have h := wave_bound a.s a.phase a.w (B := a.length) (by
    intro t
    exact Nat.cast_le.mpr ((card_le_card ((filter_subset _ _).trans
      (a.sub.trans (units_subset _ _ _)))).trans_eq (card_interval _ _)))
  simp [meanSq] at h
  exact h

theorem one_repeat (a b : Input 1) (k : ℕ) (he : 0 ≤ ε) (hA : 1 ≤ A) :
    pairPower a b k 2 ≤ cost a b k 2 ε A := by
  have hu : 1 ≤ a.length^k * b.length^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ a.length_one) (one_le_pow₀ b.length_one)
  have hh := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hu he)
  rw [pairPower,Fintype.sum_unique,Nat.cast_one,div_one]
  calc
    _ ≤ (a.length*a.square)^k * (b.length*b.square)^2 := mul_le_mul
      (pow_le_pow_left₀ (a.value_nonneg _) (one_value a) _)
      (pow_le_pow_left₀ (b.value_nonneg _) (one_value b) _) (sq_nonneg _)
      (pow_nonneg (mul_nonneg (zero_le_one.trans a.length_one) a.square_nonneg) _)
    _ = a.length^k * b.length^2 * (a.square^k * b.square^2) := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := by
      rw [cost,scaleTerm,density,Nat.cast_one,div_one,max_eq_right hu]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hu) hh)
        (mul_nonneg (pow_nonneg a.square_nonneg _) (sq_nonneg _))

theorem price_change {r C : ℕ} {D : ℝ} {U S : ℝ} (hu : 0 < U) (hs : 0 ≤ S)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hp : loss r k ≤ D * U^(ε/2))
    (h : r = C ∨ U ≤ r) :
    loss r k * scaleTerm r U S (ε/2) A ≤ scaleTerm C U S ε (D*A) := by
  have hh : density r U ≤ density C U := by
    rcases h with rfl|h
    · exact le_rfl
    · exact max_le (density_one _ _) ((div_le_one_of_le₀ h (Nat.cast_nonneg _)).trans
        (density_one _ _))
  refine (mul_le_mul_of_nonneg_right hp (scale_nonneg hu.le hs ha)).trans ?_
  rw [scaleTerm,scaleTerm]
  calc
    _ = D*A * U^ε * density r U * S := by
      have he := Real.rpow_add hu (ε/2) (ε/2)
      rw [add_halves] at he
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity)) hs

theorem repeat_of_local (he : 0 < ε) (ha : 1 ≤ A) (h : LocalEstimate k (ε/2) A)
    (hr : ∀ q r [NeZero q] [NeZero r] (hd : r ∣ q) (a b : Input q),
      pairPower a b k 2 ≤ pairPower (a.reduce hd) (b.reduce hd) k 2) :
    ∃ C, 1 ≤ C ∧ RepeatAt k ε C := by
  obtain ⟨D,hD,hd⟩ := loss_subpower k (half_pos he)
  have hc := one_le_mul_of_one_le_of_one_le hD ha
  refine ⟨D*A,hc,?_⟩
  intro q inst a b
  have hq := NeZero.pos q
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with heq|hq'
  · subst q
    exact one_repeat a b k he.le hc
  let U := a.H^k * b.H^2
  have hu : 0 < U := mul_pos (pow_pos a.pos _) (pow_pos b.pos _)
  have heq : (U:ℝ) = a.length^k * b.length^2 := by simp [U,Input.length]
  obtain ⟨r,hrq,hr',hs,hl⟩ := select_modulus (U := U) hq'
  have : NeZero r := ⟨by omega⟩
  have hg : r = q ∨ (U:ℝ) ≤ r := hl.imp_right Nat.cast_le.mpr
  have hp := price_change (Nat.cast_pos.mpr hu)
    (mul_nonneg (pow_nonneg a.square_nonneg k) (sq_nonneg b.square))
    (zero_le_one.trans ha) (zero_le_one.trans hD) (hd r U (by omega) hu hs) hg
  rw [heq] at hp
  refine (hr q r hrq a b).trans ((h r hr' _ _).trans ?_)
  simpa only [cost,Input.reduce_length,Input.reduce_square] using hp

end BoxMoments.Widths
