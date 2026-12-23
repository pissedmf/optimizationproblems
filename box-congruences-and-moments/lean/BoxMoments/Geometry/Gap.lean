module

public import BoxMoments.Geometry.Height
public import BoxMoments.Asymptotic.Generic

/-!
# Incompatibility of negative heights with simultaneous comparison

The slope of the ample height is fixed before specifying the exceptional
open. All bounded additive terms may depend on that open.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Geometry

open Asymptotic

variable {pairs : Datum → Prop} {I : Type*} {S : Scale}

def logSize (S : Scale) (i : ℕ) := Real.log (S.N i)

theorem unbounded (S : Scale) (a : ℝ) : ∀ᶠ i in U, a < logSize S i := by
  have hh : Tendsto S.N (U : Filter ℕ) atTop := tendsto_atTop.2 S.eventually
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh)).eventually
    (eventually_gt_atTop a)

theorem log_positive (S : Scale) (i : ℕ) : 0 < logSize S i :=
  Real.log_pos (by exact_mod_cast (S.large i : 1 < S.N i))

/-- The first comparison class contains the log canonical height.
All other entries have their own negative margin. -/
structure Negative (H : Heights pairs (Option I)) (x : H.Y.Point) (A θ L B : ℝ) : Prop where
  ample : H.Y.ample x ≤ A * L + B
  count : H.Y.count x ≤ B
  main : H.height x none ≤ H.Y.canonical x - θ * L + B
  rest : ∀ j, H.height x (some j) ≤ -θ * L + B

theorem excludes [Finite I] (H : Heights pairs (Option I)) (hv : Truncated pairs)
    (hc : ∀ d ∈ H.num.ray, ¬∀ i, d i < 0)
    (S : Scale) {A θ : ℝ} (ha : 1 ≤ A) (ht : 0 < θ)
    (h : ∀ O : H.Y.Point → Prop, (∀ᶠ x in H.Y.generic, O x) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in U, ∃ x, O x ∧ Negative H x A θ (logSize S i) B) : False := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  obtain ⟨η,he,hη⟩ := exists_rat_btwn (show 0 < θ/(2*A) by positivity)
  have hs := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp hη
  obtain ⟨C,hC⟩ := H.common hv hc η (by exact_mod_cast he)
  obtain ⟨B,hb,hB⟩ := h _ hC
  let K := 2 * ((η : ℝ) * B + |C| + B)
  have hd : 0 < θ - (η : ℝ) * (2*A) := sub_pos.mpr hs
  obtain ⟨i,hi,x,⟨hu,j,hj⟩,hx⟩ := ((unbounded S (K / (θ - (η : ℝ)*(2*A)))).and hB).exists
  have hlt := (div_lt_iff₀ hd).mp hi
  have hm := mul_le_mul_of_nonneg_left hx.ample he.le
  unfold K at hlt
  cases j with
  | none => linarith only [hlt,hm,hu,hj,hx.count,hx.main,le_abs_self C]
  | some j =>
    have h₁ : 0 ≤ (η : ℝ) * B := mul_nonneg he.le hb
    have h₂ : 0 ≤ (η : ℝ) * A * logSize S i :=
      mul_nonneg (mul_nonneg he.le hp.le) (log_positive S i).le
    linarith only [hlt,hm,hj,hx.rest j,h₁,h₂,hb,le_abs_self C,abs_nonneg C]

end BoxMoments.Geometry
