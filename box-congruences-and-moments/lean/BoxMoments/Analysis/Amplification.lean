module

public import BoxMoments.Analysis.Powers
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Amplifying a bilinear character sum

We move a complex phase into a weight once. The second application of
the power mean is followed by Cauchy on the actual residue profiles.
All sums here use counting measure.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β : Type*} {q r s : ℕ} [NeZero q]

def oneNorm (X : Finset α) (w : α → ℂ) : ℝ := ∑ x ∈ X, ‖w x‖

theorem oneNorm_nonneg (X : Finset α) (w : α → ℂ) : 0 ≤ oneNorm X w :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem oneNorm_sq (X : Finset α) (w : α → ℂ) :
    oneNorm X w ^ 2 ≤ (X.card : ℝ) * mass X w := by
  simpa [oneNorm, mass] using sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) (fun x => ‖w x‖)

/-- Homogeneous power mean, including the case of total weight zero. -/
theorem weighted_power (X : Finset α) (a z : α → ℂ) (hr : 0 < r) :
    ‖∑ x ∈ X, a x * z x‖ ^ r ≤ oneNorm X a ^ (r-1) * ∑ x ∈ X, ‖a x‖ * ‖z x‖ ^ r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) r).trans ?_
  simp only [norm_mul]
  rcases (oneNorm_nonneg X a).eq_or_lt with h | h
  · have hz (x : α) (hx : x ∈ X) : ‖a x‖ = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp h.symm x hx
    have hs : ∑ x ∈ X, ‖a x‖ * ‖z x‖ = 0 := sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
    rw [hs, zero_pow hr.ne']
    exact mul_nonneg (pow_nonneg (oneNorm_nonneg _ _) _) (sum_nonneg fun _ _ => by positivity)
  · have hw : ∑ x ∈ X, ‖a x‖ / oneNorm X a = 1 := by
      rw [← sum_div]
      exact div_self h.ne'
    have ht := Real.pow_arith_mean_le_arith_mean_pow X (fun x => ‖a x‖ / oneNorm X a)
      (fun x => ‖z x‖) (fun _ _ => by positivity) hw (fun _ _ => norm_nonneg _) r
    simp only [div_mul_eq_mul_div, ← sum_div, div_pow] at ht
    rw [div_le_div_iff₀ (pow_pos h _) h] at ht
    apply le_of_mul_le_mul_right _ h
    refine ht.trans_eq ?_
    rw [mul_comm (_ ^ (r-1)) _, mul_assoc, pow_sub_one_mul hr.ne']

/-- A multiplier of modulus one aligning a given complex number with the positive axis. -/
def align (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖ : ℂ) / z

theorem norm_align (z : ℂ) : ‖align z‖ = 1 := by
  unfold align
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  unfold align
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ _ hz

theorem twist_power (X : Finset α) (a z : α → ℂ) (hr : 0 < r) :
    ∃ b : α → ℂ, (∀ x, ‖b x‖ = ‖a x‖) ∧
      ‖∑ x ∈ X, a x * z x‖ ^ r ≤ oneNorm X a ^ (r-1) * ‖∑ x ∈ X, b x * z x ^ r‖ := by
  let b (x : α) := (‖a x‖ : ℂ) * align (z x ^ r)
  refine ⟨b, fun x => by simp [b, norm_align], ?_⟩
  have he : ∑ x ∈ X, b x * z x ^ r = ((∑ x ∈ X, ‖a x‖ * ‖z x‖ ^ r : ℝ) : ℂ) := by
    simp only [b, mul_assoc, align_mul, norm_pow, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  exact weighted_power _ _ _ hr

/-- The entry of a tensor product character pairing is e_q(z(x)v(y)). -/
def bilinear (X : Finset α) (Y : Finset β) (z : α → ZMod q) (v : β → ZMod q)
    (a : α → ℂ) (b : β → ℂ) := ∑ y ∈ Y, b y * wave X z a (v y)

theorem interchange (X : Finset α) (Y : Finset β) (z : α → ZMod q) (v : β → ZMod q)
    (a : α → ℂ) (b : β → ℂ) : bilinear X Y z v a b = bilinear Y X v z b a := by
  simp only [bilinear, wave, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (z x), mul_left_comm]

theorem expand_power (r : ℕ) (X : Finset α) (Y : Finset β) (z : α → ZMod q) (v : β → ZMod q)
    (a : α → ℂ) (b : β → ℂ) :
    ∑ y ∈ Y, b y * wave X z a (v y) ^ r =
      bilinear Y (box (fun _ : Fin r => X)) v (total fun _ => z) b (tensor fun _ => a) := by
  rw [interchange]
  refine sum_congr rfl fun y _ => ?_
  rw [← product_wave]
  simp

theorem oneNorm_tensor (r : ℕ) (X : Finset α) (a : α → ℂ) :
    oneNorm (box (fun _ : Fin r => X)) (tensor fun _ => a) = oneNorm X a ^ r := by
  have ht := prod_univ_sum (fun _ : Fin r => X) (fun _ x => ‖a x‖)
  simpa only [oneNorm, box, tensor, norm_prod, prod_const, card_univ, Fintype.card_fin] using ht.symm

/-- The squared Cauchy estimate after grouping equal frequencies on the first side. -/
theorem profile_cauchy (X : Finset α) (z : α → ZMod q) (a : α → ℂ) (g : ZMod q → ℂ)
    (s : ℕ) :
    (∑ x ∈ X, ‖a x‖ * ‖g (z x)‖ ^ s)^2 ≤
      meanSq (wave X z (absolute a)) * ((q : ℝ) * evenMoment s g) := by
  have e : ∑ x ∈ X, ‖a x‖ * ‖g (z x)‖ ^ s =
      ∑ t, ‖profile X z (absolute a) t‖ * ‖g t‖ ^ s := by
    rw [← sum_fiberwise X z]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_profile_absolute, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [e, energy_identity, evenMoment, mul_div_cancel₀ _ (NeZero.ne (q : ℝ))]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [mul_comm 2 s]
  simp only [pow_mul, mass]

theorem amplified (X : Finset α) (Y : Finset β) (z : α → ZMod q) (v : β → ZMod q)
    (a : α → ℂ) (b : β → ℂ) (hr : 0 < r) (hs : 0 < s) :
    ∃ b' : β → ℂ, (∀ y, ‖b' y‖ = ‖b y‖) ∧
      ‖bilinear X Y z v a b‖ ^ (r*s*2) ≤
        ((oneNorm Y b ^ 2) ^ (r-1)) ^ s *
        (((oneNorm X a ^ 2) ^ r) ^ (s-1) *
          (evenMoment r (wave X z (absolute a)) * ((q : ℝ) * evenMoment s (wave Y v b')))) := by
  obtain ⟨b', hb, ht⟩ := twist_power Y b (fun y => wave X z a (v y)) hr
  refine ⟨b', hb, ?_⟩
  rw [expand_power] at ht
  let U := box (fun _ : Fin r => X)
  let Z := total (fun _ : Fin r => z)
  let A := tensor (fun _ : Fin r => a)
  have h2 := weighted_power U A (fun x => wave Y v b' (Z x)) hs
  have h3 := profile_cauchy U Z A (wave Y v b') s
  have ee : meanSq (wave U Z (absolute A)) = evenMoment r (wave X z (absolute a)) := by
    unfold U Z A
    rw [← tensor_absolute, ← repeated_mixed, mixed]
    simp_rw [product_wave]
  rw [ee] at h3
  have ha := oneNorm_nonneg X a
  have hb' := oneNorm_nonneg Y b
  have h4 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) r) ht s
  rw [mul_pow] at h4
  have h4' := h4.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (pow_nonneg hb' _) _))
  have h5 := pow_le_pow_left₀ (by positivity) h4' 2
  rw [mul_pow, mul_pow] at h5
  rw [pow_mul, pow_mul]
  refine h5.trans ?_
  rw [show oneNorm U A = oneNorm X a ^ r from oneNorm_tensor _ _ _]
  simp only [← pow_mul]
  rw [show (r - 1) * s * 2 = 2 * (r - 1) * s by ring,
    show r * (s - 1) * 2 = 2 * r * (s - 1) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)

end BoxMoments
