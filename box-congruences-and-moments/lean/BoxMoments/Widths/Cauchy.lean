module

public import BoxMoments.Widths.Three

/-!
# Interpolation between the two endpoint volumes

If both endpoint volumes are on the same side of the modulus, taking
their geometric mean commutes with the density cutoff.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {q : ℕ} {U V M S T W ε A : ℝ}

def SameSide (q : ℕ) (U V : ℝ) := U ≤ q ∧ V ≤ q ∨ (q:ℝ) ≤ U ∧ (q:ℝ) ≤ V

theorem density_geometric (h : SameSide q U V) (he : U*V = M^2)
    (hu : 0 ≤ U) (hm : 0 ≤ M) :
    density q U * density q V = density q M ^ 2 := by
  have hn : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hM : M ≤ q := (sq_le_sq₀ hm hn).mp (by
      rw [← he,sq]
      exact mul_le_mul_of_nonneg_left h₂ hu |>.trans (mul_le_mul_of_nonneg_right h₁ hn))
    simp only [density,max_eq_left (div_le_one_of_le₀ h₁ hn),
      max_eq_left (div_le_one_of_le₀ h₂ hn),max_eq_left (div_le_one_of_le₀ hM hn),one_mul,one_pow]
  · by_cases hq : q = 0
    · simp [hq,density]
    have hp : (0:ℝ) < q := by positivity
    have hM : (q:ℝ) ≤ M := (sq_le_sq₀ hn hm).mp (by
      rw [← he,sq]
      exact mul_le_mul h₁ h₂ hn hu)
    rw [density,density,density,max_eq_right ((one_le_div hp).mpr h₁),
      max_eq_right ((one_le_div hp).mpr h₂),max_eq_right ((one_le_div hp).mpr hM),
      div_mul_div_comm,he,div_pow,sq (q:ℝ)]

theorem scale_geometric (h : SameSide q U V) (he : U*V = M^2) (hw : S*T = W^2)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : 0 ≤ M) :
    scaleTerm q U S ε A * scaleTerm q V T ε A = scaleTerm q M W ε A ^ 2 := by
  have hD := density_geometric h he hu hm
  have hE : U^ε * V^ε = (M^ε)^2 := by
    rw [← Real.mul_rpow hu hv,he,← Real.rpow_natCast_mul hm,
      ← Real.rpow_mul_natCast hm,mul_comm]
  unfold scaleTerm
  calc
    _ = A^2 * (U^ε*V^ε) * (density q U*density q V) * (S*T) := by ring
    _ = _ := by rw [hE,hD,hw]; ring

variable [NeZero q]

def average (f : ZMod q → ℝ) := (∑ u, f u) / (q:ℝ)

theorem interpolate (f g : ZMod q → ℝ) (hs : SameSide q U V) (he : U*V = M^2)
    (hw : S*T = W^2) (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : 0 ≤ M) (hn : 0 ≤ W) (ha : 0 ≤ A)
    (hf : average (fun u => f u ^ 2) ≤ scaleTerm q U S ε A)
    (hg : average (fun u => g u ^ 2) ≤ scaleTerm q V T ε A) :
    average (fun u => f u * g u) ≤ scaleTerm q M W ε A := by
  have h₁ : 0 ≤ average (fun u => f u ^ 2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h₂ : 0 ≤ average (fun u => g u ^ 2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (scale_nonneg hm hn ha)
  rw [← scale_geometric hs he hw hu hv hm]
  refine le_trans ?_ (mul_le_mul hf hg h₂ (h₁.trans hf))
  rw [average,average,average,div_mul_div_comm,div_pow,sq (q:ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

def three (a b c : Input q) := average fun u => a.value u * b.value u * c.value u

def threeCost (a b c : Input q) (ε A : ℝ) :=
  scaleTerm q (a.length*b.length*c.length) (a.square*b.square*c.square) ε A

theorem first_range (a b c : Input q) (h : RepeatAt 1 ε A) (ha : 0 ≤ A)
    (hs : SameSide q (a.length^2*c.length) (b.length^2*c.length)) :
    three a b c ≤ threeCost a b c ε A := by
  have h₁ := zero_le_one.trans a.length_one
  have h₂ := zero_le_one.trans b.length_one
  have h₃ := zero_le_one.trans c.length_one
  let d := fun u => ‖wave c.s c.phase c.w u‖
  have hd (u) : d u ^ 2 = c.value u := rfl
  have hp (z : Input q) : average (fun u => (z.value u * d u)^2) ≤
      scaleTerm q (z.length^2*c.length) (z.square^2*c.square) ε A := by
    have hh := h q c z
    rw [power_swap,cost_swap] at hh
    simpa only [average,pairPower,cost,pow_one,mul_pow,hd] using hh
  have hj := interpolate (fun u => a.value u*d u) (fun u => b.value u*d u)
    (M := a.length*b.length*c.length) (W := a.square*b.square*c.square)
    hs (by ring) (by ring) (by positivity) (by positivity) (by positivity)
    (mul_nonneg (mul_nonneg a.square_nonneg b.square_nonneg) c.square_nonneg) ha
    (hp a) (hp b)
  have ht (u) : a.value u*d u * (b.value u*d u) = a.value u*b.value u*c.value u := by
    rw [← hd]; ring
  simpa only [ht,three,threeCost] using hj

end BoxMoments.Widths
