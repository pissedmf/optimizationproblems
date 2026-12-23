module

public import BoxMoments.Analysis.Amplification
public import BoxMoments.Analysis.Profile
public import BoxMoments.Moments.Repeated

/-!
# Bilinear inverse-product sum

The proof is first given in integral powers to avoid dividing by a
possibly vanishing norm. The last result takes the real root and
recovers the normalization of the paper.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Bilinear

variable {q H K r s : ℕ} [NeZero q] {a b : ℤ} {X Y : Finset ℤ}
  {c : ZMod q} {C D ε : ℝ}

def inverseSum (X Y : Finset ℤ) (c : ZMod q) (w v : ℤ → ℂ) :=
  bilinear X Y (reciprocal (1 : ZMod q)) (reciprocal c) w v

/-- The exact analytic factor for a single interval. -/
def saving (q H r : ℕ) : ℝ := ((H : ℝ) ^ r)⁻¹ + (q : ℝ)⁻¹

theorem saving_pos (q H r : ℕ) [NeZero q] : 0 < saving q H r := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  unfold saving
  positivity

omit [NeZero q] in
theorem compare_cost (hH : 0 < H) : Repeated.cost q H r ≤ (H : ℝ)^r * saving q H r := by
  have hh : 0 < (H : ℝ)^r := by positivity
  rw [Repeated.cost, saving, mul_add, mul_inv_cancel₀ hh.ne', ← div_eq_mul_inv]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)

theorem moment_bound (hq : 1 < q) (hh : 0 < H) (hs : X ⊆ units q a H) (hc : IsUnit c)
    (hC : 0 ≤ C) (h : Repeated.Estimate r ε C) (w : ℤ → ℂ) :
    evenMoment r (wave X (reciprocal c) w) ≤
      (C * (H : ℝ)^ε * saving q H r) * ((H : ℝ) * mass X w)^r := by
  have hn := mass_nonneg X w
  refine (h q hq a H hh X hs c hc w).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (compare_cost hh)
    (by positivity : 0 ≤ C * (H : ℝ)^ε)) (by positivity : 0 ≤ mass X w ^ r)).trans_eq ?_
  rw [mul_pow]
  ring

theorem l1_upper (hs : X ⊆ interval a H) (w : ℤ → ℂ) :
    oneNorm X w ^ 2 ≤ (H : ℝ) * mass X w :=
  (oneNorm_sq X w).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hs).trans_eq (card_interval _ _))) (mass_nonneg _ _))

theorem simplify_powers (A B c d t : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (B ^ (r-1))^s * ((A^r)^(s-1) * (c * A^r * (t * (d * B^s)))) =
      (A * B)^(r*s) * (c*d*t) := by
  have ha : (A^r)^(s-1) * A^r = A^(r*s) := by rw [pow_sub_one_mul hs.ne', pow_mul]
  have hb : (B^(r-1))^s * B^s = B^(r*s) := by rw [← mul_pow, pow_sub_one_mul hr.ne', pow_mul]
  calc
    _ = ((A^r)^(s-1) * A^r) * ((B^(r-1))^s * B^s) * (c*d*t) := by ring
    _ = _ := by rw [ha, hb, mul_pow]

/-- Normalizing denominator in (7.3). -/
def denominator (X Y : Finset ℤ) (H K : ℕ) (w v : ℤ → ℂ) :=
  √((H : ℝ) * K) * twoNorm X w * twoNorm Y v

theorem denominator_sq (X Y : Finset ℤ) (H K : ℕ) (w v : ℤ → ℂ) :
    denominator X Y H K w v ^ 2 = (H * mass X w) * (K * mass Y v) := by
  rw [denominator, mul_pow, mul_pow, Real.sq_sqrt (by positivity), twoNorm_sq, twoNorm_sq]
  ring

theorem power_bound (hr : 0 < r) (hs : 0 < s) (hq : 1 < q) (hc : IsUnit c)
    (hh : 0 < H) (hk : 0 < K) (hx : X ⊆ units q a H) (hy : Y ⊆ units q b K)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h1 : Repeated.Estimate r ε C) (h2 : Repeated.Estimate s ε D)
    (w v : ℤ → ℂ) :
    ‖inverseSum X Y c w v‖ ^ (r*s*2) ≤ denominator X Y H K w v ^ (r*s*2) *
      (C*D * ((H : ℝ)*K)^ε * ((q : ℝ) * saving q H r * saving q K s)) := by
  obtain ⟨v', hv, ht⟩ := amplified X Y (reciprocal (1 : ZMod q)) (reciprocal c) w v hr hs
  have hm₁ := moment_bound hq hh hx (isUnit_one (M := ZMod q)) hC h1 (absolute w)
  have hm₂ := moment_bound hq hk hy hc hD h2 v'
  rw [mass_absolute] at hm₁
  rw [show mass Y v' = mass Y v by simp only [mass, hv]] at hm₂
  have ha := l1_upper (hx.trans (units_subset _ _ _)) w
  have hb := l1_upper (hy.trans (units_subset _ _ _)) v
  have hw0 := mass_nonneg X w
  have hv0 := mass_nonneg Y v
  have hf := saving_pos q H r
  have ht₁ := pow_le_pow_left₀ (sq_nonneg _) ha r
  have ht₂ := pow_le_pow_left₀ (sq_nonneg _) hb (r-1)
  have ht₃ := pow_le_pow_left₀ (by positivity) ht₁ (s-1)
  have ht₄ := pow_le_pow_left₀ (by positivity) ht₂ s
  have hn : 0 ≤ evenMoment s (wave Y (reciprocal c) v') := by unfold evenMoment; positivity
  have hn' : 0 ≤ evenMoment r (wave X (reciprocal (1 : ZMod q)) (absolute w)) := by
    unfold evenMoment
    positivity
  have hmul := mul_le_mul hm₁ (mul_le_mul_of_nonneg_left hm₂ (by positivity : (0 : ℝ) ≤ q))
    (by positivity) (by positivity)
  have hu := mul_le_mul ht₃ hmul (by positivity) (by positivity)
  refine ht.trans ((mul_le_mul ht₄ hu (by positivity) (by positivity)).trans_eq ?_)
  rw [simplify_powers _ _ _ _ _ hr hs, mul_comm (r*s) 2, pow_mul (denominator X Y H K w v) 2, denominator_sq,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem take_root {L N J V A : ℝ} {t : ℕ} (ht : 0 < t)
    (hl : 0 ≤ L) (hn : 0 ≤ N) (hj : 0 ≤ J) (hv : 0 ≤ V) (ha : 0 ≤ A)
    (h : L ^ t ≤ N ^ t * (A * V ^ (ε * (t : ℝ)) * J)) :
    L / N ≤ A ^ ((t : ℝ)⁻¹) * V ^ ε * J ^ ((t : ℝ)⁻¹) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  rcases hn.eq_or_lt with h0 | hp
  · rw [← h0, div_zero]
    positivity
  have hh : (L / N)^t ≤ A * V ^ (ε * (t : ℝ)) * J := by
    rw [div_pow, div_le_iff₀ (pow_pos hp _), mul_comm]
    exact h
  have hroot := Real.rpow_le_rpow (pow_nonneg (div_nonneg hl hn) _) hh (inv_pos.mpr ht').le
  rw [← Real.rpow_natCast, Real.rpow_rpow_inv (div_nonneg hl hn) ht'.ne',
    Real.mul_rpow (by positivity) hj, Real.mul_rpow ha (by positivity), ← Real.rpow_mul hv,
    mul_assoc ε, mul_inv_cancel₀ ht'.ne', mul_one] at hroot
  exact hroot

/-- The bilinear estimate with constants uniform in the modulus and both intervals. -/
theorem inverse_product (hr : 0 < r) (hs : 0 < s) (he : 0 < ε)
    (h1 : Leading.StrictRanges (fun _ : Fin r => 1))
    (h2 : Leading.StrictRanges (fun _ : Fin s => 1)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ c : ZMod q, IsUnit c →
    ∀ (a b : ℤ) (H K : ℕ), 0 < H → 0 < K → ∀ X ⊆ units q a H, ∀ Y ⊆ units q b K,
    ∀ w v : ℤ → ℂ, ‖inverseSum X Y c w v‖ / denominator X Y H K w v ≤
      A * ((H : ℝ)*K)^ε * ((q : ℝ) * saving q H r * saving q K s) ^ (((r*s*2 : ℕ) : ℝ)⁻¹) := by
  have ht : 0 < r*s*2 := by positivity
  have hη : 0 < ε * ((r*s*2 : ℕ) : ℝ) := by positivity
  obtain ⟨C, hC, hC'⟩ := Repeated.all_moduli hr hη h1
  obtain ⟨D, hD, hD'⟩ := Repeated.all_moduli hs hη h2
  refine ⟨(C*D)^(((r*s*2 : ℕ) : ℝ)⁻¹), by positivity, ?_⟩
  intro q inst hq c hc a b H K hh hk X hx Y hy w v
  have hw := twoNorm_nonneg X w
  have hv := twoNorm_nonneg Y v
  have hh' := saving_pos q H r
  have hk' := saving_pos q K s
  exact take_root ht (norm_nonneg _) (by unfold denominator; positivity) (by positivity)
    (by positivity) (by positivity) (power_bound hr hs hq hc hh hk hx hy hC hD hC' hD' w v)

end BoxMoments.Bilinear
