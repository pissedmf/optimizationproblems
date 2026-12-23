module

public import ModularHyperbolas.Height
public import ModularHyperbolas.Support

/-!
# Height comparison for repeated polynomial equations

This module separates the geometric input of Section 3 from the arithmetic
of coefficient lifting and the choice of the error in (V). The geometric
input consists of a fixed model with a chart outside a polynomial exception,
blowup height estimates and local comparisons. We prove the transfer of
smooth congruences to every lift, sum the full prime powers, and bound the
coordinate heights explicitly. The chart and the exceptional polynomial are
chosen before any restriction on the sizes of the lifted coefficients.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Support

open MvPolynomial Filter

variable {n D r q : ℕ}

/-- An integral lift indexed by the full coefficient block of Section 3. -/
def liftedEquation (a : ↥(exponents n D) → ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i, monomial i.val (a i : ℤ)

/-- Agreement on the coefficient block guarantees agreement after reduction. -/
theorem liftedEquation_map {F : MvPolynomial (Fin n) ℤ} (hF : F.totalDegree ≤ D)
    {a : ↥(exponents n D) → ℕ}
    (hc : ∀ i, (a i : ZMod q) = ((F.coeff i.val : ℤ) : ZMod q)) :
    MvPolynomial.map (Int.castRingHom (ZMod q)) (liftedEquation a) =
    MvPolynomial.map (Int.castRingHom (ZMod q)) F := by
  have hF' : (∑ i : ↥(exponents n D), monomial i.val (F.coeff i.val)) = F := by
    rw [Finset.sum_coe_sort _ (fun i => monomial i (F.coeff i))]
    refine Eq.trans ?_ F.as_sum.symm
    refine (Finset.sum_subset (fun i hi => mem_exponents.mpr ((le_totalDegree hi).trans hF))
      (fun i _ hi => ?_)).symm
    rw [notMem_support_iff.mp hi, map_zero]
  conv_rhs => rw [← hF']
  simp only [liftedEquation, map_sum, map_monomial, map_natCast, Int.coe_castRingHom, hc]

/-- The original site still satisfies the lifted equation modulo every
prime power dividing the modulus, with nonzero gradient modulo its prime. -/
theorem liftedEquation_at_site {F : MvPolynomial (Fin n) ℤ} (hF : F.totalDegree ≤ D)
    {a : ↥(exponents n D) → ℕ}
    (hc : ∀ i, (a i : ZMod q) = ((F.coeff i.val : ℤ) : ZMod q))
    {H : Fin n → ℕ} {x : Fin n → ℤ} (hx : x ∈ smoothSites q H F)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p ^ e ∣ q) :
    (eval x (liftedEquation a) : ZMod (p ^ e)) = 0 ∧
      ∃ j, (eval x (pderiv j (liftedEquation a)) : ZMod p) ≠ 0 := by
  have hvalue : (eval x (liftedEquation a) : ZMod q) = 0 := by
    change Int.castRingHom (ZMod q) _ = 0
    rw [map_eval, liftedEquation_map hF hc, ← map_eval]
    exact hx.2.1
  have hpd : p ∣ q := (dvd_pow_self p he.ne').trans hd
  obtain ⟨j, hj⟩ := hx.2.2 p hp hpd
  have hpartial : (eval x (pderiv j (liftedEquation a)) : ZMod q) =
      (eval x (pderiv j F) : ZMod q) := by
    change Int.castRingHom (ZMod q) (eval x _) = Int.castRingHom (ZMod q) (eval x _)
    rw [map_eval, map_eval, ← pderiv_map, ← pderiv_map, liftedEquation_map hF hc]
  constructor
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hd (ZMod (p ^ e))) hvalue
  · refine ⟨j, ?_⟩
    have h := congrArg (ZMod.castHom hpd (ZMod p)) hpartial
    rw [map_intCast, map_intCast] at h
    exact h ▸ hj

/-- Prime powers with multiplicity, as needed for the exceptional height. -/
theorem log_eq_sum_primeFactors (hq : q ≠ 0) :
    Real.log q = ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hq, Nat.cast_prod]
  rw [Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- Coordinate height on the integral chart. -/
def coordinateHeight (a : ↥(exponents n D) → ℕ) (x : Fin r → Fin n → ℤ) : ℝ :=
  (∑ i, Real.log (max 1 (a i) : ℕ)) +
    ∑ i, ∑ j, Real.log (max 1 (x i j).natAbs : ℕ)

theorem coordinateHeight_nonneg (a : ↥(exponents n D) → ℕ) (x : Fin r → Fin n → ℤ) :
    0 ≤ coordinateHeight a x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)

/-- The size of the lifts contributes only an additive term. -/
theorem coordinateHeight_le {a : ↥(exponents n D) → ℕ} {x : Fin r → Fin n → ℤ}
    {B : ℕ} (hB : 0 < B) (hq : 0 < q) (ha : ∀ i, a i < B * q)
    {H : Fin n → ℕ} (hH : ∀ j, 0 < H j) (hx : ∀ i, x i ∈ box 0 H) :
    coordinateHeight a x ≤
      (r * Real.log (volume H) + (exponents n D).card * Real.log q) +
        (exponents n D).card * Real.log B := by
  have hcoeff (i : ↥(exponents n D)) :
      Real.log (max 1 (a i) : ℕ) ≤ Real.log B + Real.log q := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    exact Nat.cast_le.mpr (max_le (Nat.mul_pos hB hq) (ha i).le)
  have hbox (i : Fin r) :
      (∑ j, Real.log (max 1 (x i j).natAbs : ℕ)) ≤ Real.log (volume H) := by
    rw [volume, Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (hH j).ne')]
    apply Finset.sum_le_sum
    intro j _
    have hs := hx i j
    simp only [Pi.zero_apply, zero_add] at hs
    apply Real.log_le_log (by positivity)
    exact Nat.cast_le.mpr (max_le (hH j) (by omega))
  apply le_trans (add_le_add (Finset.sum_le_sum (fun i _ => hcoeff i))
    (Finset.sum_le_sum (fun i _ => hbox i)))
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Geometric height estimates for a lift of an integral tuple. Here `hE`
is the exceptional height. The function `localE` allows bounded local
corrections whose total contribution is included in the additive error `C`. -/
structure LiftBounds (Y : HeightDatum) (A C : ℝ) (a : ↥(exponents n D) → ℕ)
    (x : Fin r → Fin n → ℤ) (y : Y.Point) (hE : ℝ) (localE : ℕ → ℝ) : Prop where
  truncated : Y.truncated y ≤ C
  ample : Y.ample y ≤ A * coordinateHeight a x + C
  discrepancy : -coordinateHeight a x + ((r : ℝ) - 1) * hE ≤ Y.logCanonical y + C
  global : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∑ p ∈ s, localE p ≤ hE + C
  comparison : ∀ p e : ℕ, p.Prime → 0 < e →
    (∀ i, (eval (x i) (liftedEquation a) : ZMod (p ^ e)) = 0 ∧
      ∃ j, (eval (x i) (pderiv j (liftedEquation a)) : ZMod p) ≠ 0) →
    (e : ℝ) * Real.log p ≤ localE p

/-- Summing the local comparisons recovers `log q`, including all exponents. -/
theorem LiftBounds.exceptional {Y : HeightDatum} {A C hE : ℝ}
    {a : ↥(exponents n D) → ℕ} {x : Fin r → Fin n → ℤ} {y : Y.Point} {localE : ℕ → ℝ}
    (h : LiftBounds Y A C a x y hE localE) (hq : q ≠ 0)
    {F : MvPolynomial (Fin n) ℤ} (hF : F.totalDegree ≤ D)
    (hc : ∀ i, (a i : ZMod q) = ((F.coeff i.val : ℤ) : ZMod q))
    {H : Fin n → ℕ} (hx : ∀ i, x i ∈ smoothSites q H F) :
    Real.log q ≤ hE + C := by
  rw [log_eq_sum_primeFactors hq]
  apply le_trans _ (h.global q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp))
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have he := hp'.factorization_pos_of_dvd hq hd
  have hpow := (hp'.pow_dvd_iff_le_factorization (k := q.factorization p) hq).mpr le_rfl
  exact h.comparison p _ hp' he (fun i => liftedEquation_at_site hF hc (hx i) hp' he hpow)

/-- A fixed blowup model and a chart lifting every integral tuple off a proper
polynomial exception into a specified generic set. Neither this geometric
input nor the truncated inequality is proved in this module. In particular
the choice of chart is independent of both the modulus and the lift budget. -/
def RepetitionGeometry (models : HeightDatum → Prop) (n D : ℕ) (γ : ℝ) : Prop :=
  ∀ r : ℕ, 4 * (((exponents n D).card : ℝ) + 1) < (r : ℝ) * γ →
    ∃ Y, models Y ∧ ∃ A C : ℝ, 0 < A ∧
      ∀ U ∈ Y.generic, ∃ P : MvPolynomial (↥(exponents n D) ⊕ (Fin r × Fin n)) ℚ, P ≠ 0 ∧
        ∀ (a : ↥(exponents n D) → ℕ) (x : Fin r → Fin n → ℤ),
          eval (Sum.elim (fun i => (a i : ℚ)) (fun p : Fin r × Fin n => (x p.1 p.2 : ℚ))) P ≠ 0 →
          ∃ y ∈ U, ∃ hE localE, LiftBounds Y A C a x y hE localE

/-- Apply (V) on the fixed model with a small rational error and only then
fix the coefficient budget. This gives the uniform cost inequality of §3. -/
theorem repetitionCost_of_geometry {models : HeightDatum → Prop} {n D : ℕ} {γ : ℝ}
    (hg : 0 < γ) (hV : TruncatedInequality models) (h : RepetitionGeometry models n D γ) :
    RepetitionCost n D γ := by
  intro r hr
  have hr1 : 1 ≤ (r : ℝ) := by
    have hr0 : 0 < r := by
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, zero_mul] at hr
      exact (by positivity : (0 : ℝ) ≤ 4 * (((exponents n D).card : ℝ) + 1)).not_gt hr
    exact_mod_cast hr0
  obtain ⟨Y, hm, A, C, hA, hchart⟩ := h r hr
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < (γ / 4) / A)
  have heta : (η : ℝ) * A ≤ γ / 4 := ((lt_div_iff₀ hA).mp hη').le
  obtain ⟨C', hgen⟩ := hV Y hm η (by exact_mod_cast hη)
  let U := {y : Y.Point | Y.logCanonical y ≤ Y.truncated y + (η : ℝ) * Y.ample y + C'}
  obtain ⟨P, hP, hlift⟩ := hchart U hgen
  refine ⟨P, hP, fun B hB => ⟨(1 + γ / 4) * ((exponents n D).card * Real.log B) +
    ((r : ℝ) - 1) * C + 2 * C + (η : ℝ) * C + C', ?_⟩⟩
  intro q hq H hH _ F hF a ha hc x hx heval
  obtain ⟨y, hy, hE, localE, hb⟩ := hlift a x heval
  change Y.logCanonical y ≤ Y.truncated y + (η : ℝ) * Y.ample y + C' at hy
  have hq0 : 0 < q := by omega
  have hex := hb.exceptional hq0.ne' hF hc hx
  have hexc := mul_le_mul_of_nonneg_left hex (sub_nonneg.mpr hr1)
  have hamp := mul_le_mul_of_nonneg_left hb.ample hη.le
  have hsmall := mul_le_mul_of_nonneg_right heta (coordinateHeight_nonneg a x)
  have hcoord := mul_le_mul_of_nonneg_left
    (coordinateHeight_le hB hq0 ha hH (fun i => (hx i).1)) (by positivity : 0 ≤ 1 + γ / 4)
  linarith only [hy, hexc, hb.discrepancy, hb.truncated, hamp, hsmall, hcoord]

end ModularHyperbolas.Support
