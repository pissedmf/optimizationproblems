module

public import ModularHyperbolas.Height
public import ModularHyperbolas.Motion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
# From orders and heights to the strict-range contradiction

The model and lifting properties below are the geometric inputs, specified
before the error in the height inequality is chosen. We allow lifts on a
subsequence. Only the base coefficient `C₁` must work for all fibre powers.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas

open Filter Finset

/-- Data for one fixed fibre power in Sections 7–10. The fields name the
properties still required of its geometric realization. The order and
multiplicity functions are common to all points on this model. -/
structure IncidenceModel (models : HeightDatum → Prop) (A E r : ℕ)
    (q U : ℕ → ℕ) (t C₁ : ℝ) where
  Y : HeightDatum
  allowed : models Y
  W : Type
  mult : W → ℕ
  ord : W → ℝ
  k : ℕ
  kpos : 0 < k
  effective : ∀ w, 0 ≤ ord w
  /-- Local curve data and the coefficient expansions of Section 9. -/
  expansions : ∀ w, 0 < mult w → ∃ curve : Finset (Fin r) → Order.Profile (Fin r),
    (∀ T ∈ (univ : Finset (Fin r)).powersetCard A, (curve T).Valid T E (mult w)) ∧
    Order.HasExpansions univ A (mult w) curve (ord w) k
  hL : Y.Point → ℝ
  hF : Y.Point → ℝ
  /-- Height comparison off the support of an effective difference. -/
  compare : ∀ z : ℝ, 0 ≤ z → (∀ w, z * mult w ≤ ord w / k) →
    ∃ B : ℝ, ∀ᶠ y in Y.generic, z * hF y ≤ hL y + B
  /-- The slope of the ample height is fixed before avoiding exceptions. -/
  C₂ : ℝ
  C₂pos : 0 < C₂
  /-- Simultaneous avoidance and estimates on the resulting lifts.
  The error `B` may depend on the open and on this fibre power. -/
  lift : ∀ P : Y.Point → Prop, (∀ᶠ y in Y.generic, P y) → ∃ B : ℝ,
    ∃ᶠ i in atTop, ∃ y, P y ∧
      Real.log (q i) ≤ hF y + B ∧
      Y.truncated y ≤ B ∧
      Y.ample y ≤ C₂ * Real.log (q i) + B ∧
      hL y ≤ Y.logCanonical y + t * r * Real.log (U i) + C₁ * Real.log (q i) + B

variable {models : HeightDatum → Prop} {A E r : ℕ} {q U : ℕ → ℕ} {γ t C₁ : ℝ}

/-- From all the strict-weight estimates on the model to the height comparison
for the actual coefficient `R_r - 1`. -/
theorem IncidenceModel.lower (X : IncidenceModel models A E r q U t C₁)
    (hA : 1 ≤ A) (hr : A ≤ r) (hR : 1 ≤ Order.rate A E r) :
    ∃ B : ℝ, ∀ᶠ y in X.Y.generic, (Order.rate A E r - 1) * X.hF y ≤ X.hL y + B := by
  apply X.compare _ (sub_nonneg.mpr hR)
  simpa only [card_univ, Fintype.card_fin] using
    Order.divisor_bound_of_strict (univ : Finset (Fin r)) A E hA (by simpa using hr)
      X.mult X.ord X.k X.kpos X.effective (fun w hw => by
        obtain ⟨curve, hvalid, hex⟩ := X.expansions w hw
        exact ⟨curve, hvalid, Order.strictMotion_of_expansions _ _ _ _ _ _ hex⟩)

/-- The lower and upper height estimates can be applied at the same points.
Choose a rational error first. Only then choose the lifts. -/
theorem IncidenceModel.cost (X : IncidenceModel models A E r q U t C₁)
    (hV : TruncatedInequality models) (hA : 1 ≤ A) (hr : A ≤ r)
    (hR : 1 ≤ Order.rate A E r) (hq : ∀ i, 1 ≤ q i) :
    ∃ B : ℝ, ∃ᶠ i in atTop, (Order.rate A E r - 1) * Real.log (q i) ≤
      t * r * Real.log (U i) + (C₁ + 1) * Real.log (q i) + B := by
  obtain ⟨η, heta, hη⟩ := exists_rat_btwn (one_div_pos.mpr X.C₂pos)
  obtain ⟨C, hc⟩ := hV X.Y X.allowed η (by exact_mod_cast heta)
  obtain ⟨D, hd⟩ := X.lower hA hr hR
  obtain ⟨B, hb⟩ := X.lift _ (hc.and hd)
  refine ⟨(Order.rate A E r - 1) * B + D + C + (η : ℝ) * B + 2 * B, ?_⟩
  refine hb.mono ?_
  rintro i ⟨y, ⟨hcan, hcomp⟩, hf, hn, hamp, hl⟩
  have hlog := Real.log_nonneg (show 1 ≤ (q i : ℝ) by exact_mod_cast hq i)
  have hsmall := mul_le_mul_of_nonneg_right ((lt_div_iff₀ X.C₂pos).mp hη).le hlog
  linarith only [hsmall, hcan, hcomp, hn, hl,
    mul_le_mul_of_nonneg_left hamp heta.le, mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hR)]

/-- The threshold and interpolation inputs from Sections 4–7, together with
the models they must supply. All choices preceding `r` are uniform in `r`.
The point sequences used by `lift` need only exist for arbitrarily large indices. -/
def FibrePowers (models : HeightDatum → Prop) (q U : ℕ → ℕ) : Prop :=
  ∃ threshold : ℝ, 0 < threshold ∧ ∀ η : ℝ, 0 < η → η < threshold →
    ∀ s t : ℚ, threshold < (s : ℝ) → s < t →
    ∃ A E : ℕ, 1 ≤ A ∧ 1 ≤ E ∧ threshold - η ≤ (A : ℝ) / E ∧
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ r in atTop,
      Nonempty (IncidenceModel models A E r q U t C₁)

/-- A comparison cannot persist in the strict range. In particular no
assumption on the asymptotic size of an additive error as `r` grows is needed. -/
theorem no_fibre_powers (hV : TruncatedInequality models)
    (hg : 0 < γ) (hg' : γ < 1 / 2) (hq : ∀ i, 1 ≤ q i) (hu : ∀ i, 1 ≤ U i)
    (hcap : ∀ i, (U i : ℝ) ≤ (q i : ℝ) ^ (1 - γ))
    (hlim : Tendsto q atTop atTop) : ¬ FibrePowers models q U := by
  rintro ⟨l, hl, hf⟩
  let η := γ * l / 2
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < l := by unfold η; nlinarith
  have hγ' : 0 < 1 - γ := by linarith
  have hle : l < (l - η) / (1 - γ) := by
    rw [lt_div_iff₀ hγ']
    unfold η
    nlinarith
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn hle
  obtain ⟨s, hs, hst⟩ := exists_rat_btwn ht
  obtain ⟨A, E, ha, _, hρ, C₁, hc, hp⟩ :=
    hf η hη hη' s t hs (by exact_mod_cast hst)
  have hgap := ((lt_div_iff₀ hγ').mp ht').trans_le hρ
  obtain ⟨r, ⟨⟨X⟩, hr⟩, hbig⟩ :=
    ((hp.and (eventually_ge_atTop A)).and
      (Anchors.eventually_gap A _ _ _ C₁ hgap)).exists
  have ht0 := hl.trans ht
  have htr : 0 ≤ (t : ℝ) * r := by positivity
  let κ := Order.rate A E r - 1 - ((t : ℝ) * r * (1 - γ) + (C₁ + 1))
  have hκ : 0 < κ := by
    unfold κ Order.rate
    linarith only [hbig]
  have hR : 1 ≤ Order.rate A E r := by
    unfold κ at hκ
    linarith [mul_nonneg htr hγ'.le]
  obtain ⟨B, hb⟩ := X.cost hV ha hr hR hq
  have hlog : Tendsto (fun i => Real.log (q i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)
  obtain ⟨i, hi, hi'⟩ := (hb.and_eventually (hlog.eventually (eventually_gt_atTop (B / κ)))).exists
  have hu' : (0 : ℝ) < U i := by exact_mod_cast (show 0 < U i from hu i)
  have hq' : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i from hq i)
  have hlogU := Real.log_le_log hu' (hcap i)
  rw [Real.log_rpow hq'] at hlogU
  have hlt : B < Real.log (q i) * κ := (div_lt_iff₀ hκ).mp hi'
  unfold κ at hlt
  linarith only [hi, hlt, mul_le_mul_of_nonneg_left hlogU htr]

end ModularHyperbolas
