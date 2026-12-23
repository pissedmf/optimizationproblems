module

public import ModularHyperbolas.Avoidance
public import ModularHyperbolas.Height
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Section 5. The auxiliary prime and the diagonal

The prime number theorem can be avoided. With a fixed rejection budget `D`,
Bertrand's postulate supplies `2 * D + 1` candidate primes in an interval of
bounded ratio. This changes the implied constant but preserves the exponent.

The geometry of the diagonal blowup, relative positivity, specialization to a
polynomial exception and the local height estimates are explicit inputs.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas

open Finset Filter

namespace Collision

/-- A finite supply of primes independent of the original modulus. -/
theorem candidate_primes (T : ℕ) (hT : 0 < T) (k : ℕ) :
    ∃ P : Finset ℕ, #P = k ∧ ∀ p ∈ P, p.Prime ∧ T < p ∧ p ≤ 2 ^ k * T := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨P, hc, hp⟩ := ih
    obtain ⟨p, hpr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * T) (by positivity)
    have hne : p ∉ P := fun h => hlt.not_ge (hp p h).2.2
    refine ⟨insert p P, by rw [card_insert_of_notMem hne, hc], ?_⟩
    intro x hx
    rw [pow_succ', mul_assoc]
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hpr, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hlt, hle⟩
    · obtain ⟨h1,h2,h3⟩ := hp x hx
      exact ⟨h1,h2,h3.trans (by omega)⟩

/-- At most `D` large primes can divide a nonzero chart value bounded by `T^D`. -/
theorem bad_primes {T D a : ℕ} (hT : 1 < T) (ha : 0 < a) (hab : a ≤ T ^ D)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ T < p) :
    #(P.filter fun p => p ∣ a) ≤ D := by
  let S := P.filter fun p => p ∣ a
  have hd : ∏ p ∈ S, p ∣ a := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd a)
    apply prod_dvd_prod_of_subset S a.primeFactors id
    intro p h
    obtain ⟨hm, hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hp p hm).1, hd, ha.ne'⟩
  have hle : T ^ #S ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod fun p h => (hp p (mem_filter.mp h).1).2.le
  by_contra! h
  exact (Nat.pow_lt_pow_right hT h).not_ge (hle.trans ((Nat.le_of_dvd ha hd).trans hab))

/-- Some prime keeps at least half the sites on the chosen chart. -/
theorem good_prime {α : Type*} (S : Finset α) (chart : α → ℕ)
    {T D : ℕ} (hT : 1 < T) (ha : ∀ x ∈ S, 0 < chart x ∧ chart x ≤ T ^ D) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ 2 ^ (2 * D + 1) * T ∧
      #S ≤ 2 * #(S.filter fun x => ¬p ∣ chart x) := by
  obtain ⟨P, hc, hp⟩ := candidate_primes T (by omega) (2 * D + 1)
  have hs : (∑ p ∈ P, 2 * #(S.filter fun x => p ∣ chart x)) ≤ ∑ _ ∈ P, #S := by
    rw [← mul_sum]
    simp_rw [card_filter]
    rw [sum_comm]
    have hsum : (∑ x ∈ S, ∑ p ∈ P, if p ∣ chart x then 1 else 0) ≤ ∑ _ ∈ S, D := by
      refine sum_le_sum fun x hx => ?_
      rw [← card_filter]
      exact bad_primes hT (ha x hx).1 (ha x hx).2 P (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
    refine (Nat.mul_le_mul_left _ hsum).trans ?_
    simp only [sum_const, smul_eq_mul, hc]
    nlinarith
  obtain ⟨p, hm, hle⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) hs
  refine ⟨p, (hp p hm).1, (hp p hm).2.1, (hp p hm).2.2, ?_⟩
  have := card_filter_add_card_filter_not (s := S) (fun x => p ∣ chart x)
  omega

variable {n : ℕ}

/-- Integer sites are represented as rational points to apply the polynomial
avoidance lemma. Here we reduce their integer numerators. -/
def residue (p : ℕ) (x : Fin n → ℚ) : Fin n → ZMod p :=
  fun j => ((x j).num : ZMod p)

/-- Pigeonhole in at most `p^3` residue classes. -/
theorem large_class (hn : n ≤ 3) (S : Finset (Fin n → ℚ)) (chart : (Fin n → ℚ) → ℕ)
    {D L : ℕ} {X : ℝ} (hX : 2 ≤ X) (hlarge : 4 * (2 ^ (2 * D + 2) : ℝ) ^ 3 ≤ X)
    (hS : X ^ 6 ≤ #S) (hL : (L : ℝ) ≤ 2 * X)
    (ha : ∀ x ∈ S, 0 < chart x ∧ (chart x : ℝ) ≤ X ^ D) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧ ∃ F ⊆ S, L ≤ #F ∧
      (∀ x ∈ F, ¬p ∣ chart x) ∧ ∀ x ∈ F, ∀ y ∈ F, residue p x = residue p y := by
  let T := ⌈X⌉₊
  have hXT : X ≤ T := Nat.le_ceil _
  have hX₀ : 0 ≤ X := by linarith
  have hT : 1 < T := by exact_mod_cast (show (1 : ℝ) < T by linarith)
  have hT' : (T : ℝ) ≤ 2 * X := by
    have : (T : ℝ) < X + 1 := Nat.ceil_lt_add_one hX₀
    linarith
  have ha' (x) (hx : x ∈ S) : 0 < chart x ∧ chart x ≤ T ^ D := by
    exact ⟨(ha x hx).1, by exact_mod_cast ((ha x hx).2.trans (pow_le_pow_left₀ hX₀ hXT D))⟩
  obtain ⟨p, hp, htp, hpT, hgood⟩ := good_prime S chart hT ha'
  let K := (2 ^ (2 * D + 2) : ℝ)
  have hpx : (p : ℝ) ≤ K * X := by
    have hp' : (p : ℝ) ≤ 2 ^ (2 * D + 1) * T := by exact_mod_cast hpT
    unfold K
    rw [pow_succ, mul_assoc]
    exact hp'.trans (mul_le_mul_of_nonneg_left hT' (by positivity))
  have hb : 2 * p ^ 3 * L ≤ #S := by
    have hb' : 2 * (p : ℝ) ^ 3 * L ≤ #S := by
      calc
        _ ≤ 2 * (K * X) ^ 3 * (2 * X) := by gcongr
        _ = (4 * K ^ 3) * X ^ 4 := by ring
        _ ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right hlarge (by positivity)
        _ = X ^ 5 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ _ := hS
    exact_mod_cast hb'
  have : NeZero p := ⟨hp.ne_zero⟩
  let W := S.filter fun x => ¬p ∣ chart x
  have hcard : #(univ : Finset (Fin n → ZMod p)) * L ≤ #W := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hn)).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc]
    exact hb.trans hgood
  obtain ⟨y, _, hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := @residue n p) (fun x _ => mem_univ _) univ_nonempty hcard
  refine ⟨p, hp, hXT.trans_lt (by exact_mod_cast htp), W.filter (fun x => residue p x = y),
    (filter_subset _ _).trans (filter_subset _ _), hy, ?_, ?_⟩
  · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
  · exact fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

open MvPolynomial

/-- A finite specialization of the open in Section 5 at a given scale `X`.
The natural number `chart x` can be the absolute value of a product of
nonvanishing chart tests and a fixed integer carrying primes of bad reduction.
The sites are integral, represented over the rationals. -/
structure Sample (n r D : ℕ) (X : ℝ) where
  S : Finset (Fin n → ℚ)
  integral : ∀ x ∈ S, ∀ j, (x j).den = 1
  size : X ^ 6 ≤ S.card
  chart : (Fin n → ℚ) → ℕ
  bound : ∀ x ∈ S, 0 < chart x ∧ (chart x : ℝ) ≤ X ^ D
  V : Set (Fin n → ℚ)
  test : MvPolynomial (Fin r × Fin n) ℚ
  witness : ∃ v : Fin r → Fin n → ℚ, (∀ j, v j ∈ V) ∧ eval (Function.uncurry v) test ≠ 0
  sparse : Support.SparseZeros S V test.totalDegree ⌊X⌋₊

/-- In a large enough sample, there are distinct points on the chart
avoiding the exceptional polynomial and colliding modulo one auxiliary prime. -/
theorem Sample.select {r D : ℕ} {X : ℝ} (A : Sample n r D X)
    (hn : n ≤ 3) (hr : r ≤ X) (hX : 2 ≤ X)
    (hlarge : 4 * (2 ^ (2 * D + 2) : ℝ) ^ 3 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧ ∃ x : Fin r → Fin n → ℚ,
      (∀ j, x j ∈ A.S) ∧ Function.Injective x ∧ eval (Function.uncurry x) A.test ≠ 0 ∧
      (∀ j, ¬p ∣ A.chart (x j)) ∧ ∀ j k, residue p (x j) = residue p (x k) := by
  have hL : ((⌊X⌋₊ + r : ℕ) : ℝ) ≤ 2 * X := by
    rw [Nat.cast_add]
    linarith [Nat.floor_le (by linarith : 0 ≤ X)]
  obtain ⟨p, hp, hxp, F, hF, hsize, hgood, hred⟩ :=
    large_class hn A.S A.chart hX hlarge A.size hL A.bound
  have hnz : Support.SparseZeros F A.V A.test.totalDegree ⌊X⌋₊ :=
    fun f hf hv T hT => A.sparse f hf hv T (hT.trans hF)
  obtain ⟨v, hv, hne⟩ := A.witness
  obtain ⟨x, hx, hi, he⟩ :=
    Support.distinct_sites (fun _ => F) (fun _ => A.V) (fun _ => hnz)
      (fun _ => by simpa using hsize) A.test le_rfl v hv hne
  exact ⟨p, hp, hxp, x, fun j => hF (hx j), hi, he, fun j => hgood _ (hx j),
    fun j k => hred _ (hx j) _ (hx k)⟩

end Collision

open Collision

/-- The discrepancy coefficient on the blowup of the small diagonal. -/
def diagonalCost (d r : ℕ) : ℝ := (d : ℝ) * (r - 1 : ℝ) - 1

/-- Numerical data required on the diagonal blowup in a fixed fibre power.
The two ample-height slopes are fixed before applying the height inequality.
We may use the same upper bound for both of them. -/
structure DiagonalModel (models : HeightDatum → Prop) (M : ℕ → ℕ)
    (n d r : ℕ) (σ C₀ : ℝ) where
  Y : HeightDatum
  allowed : models Y
  base : Y.Point → ℝ
  downstairs : Y.Point → ℝ
  ampleDown : Y.Point → ℝ
  exceptional : Y.Point → ℝ
  slope : ℝ
  pos : 0 < slope
  /-- The pseudo-effective relative class after a small ample perturbation. -/
  relative : ∀ ν : ℚ, 0 < ν → ∃ B : ℝ, ∀ᶠ y in Y.generic,
    base y ≤ downstairs y + (ν : ℝ) * ampleDown y + B
  /-- Logarithmic pullback at the smooth diagonal. -/
  blowup : ∃ B : ℝ, ∀ᶠ y in Y.generic,
    downstairs y + diagonalCost d r * exceptional y ≤ Y.logCanonical y + B
  /-- For each required open, specialize its polynomial test on arbitrarily
  large fibres. Every off-exception collision there gives the indicated height
  comparisons. Neither the prime nor the tuple is supplied in this field. -/
  charts : ∀ P : Y.Point → Prop, (∀ᶠ y in Y.generic, P y) → ∃ (D : ℕ) (B : ℝ),
    ∃ᶠ i in atTop, ∃ A : Sample n r D ((M i : ℝ) ^ σ),
      ∀ p : ℕ, p.Prime → ∀ x : Fin r → Fin n → ℚ,
        (∀ j, x j ∈ A.S) → Function.Injective x →
        MvPolynomial.eval (Function.uncurry x) A.test ≠ 0 →
        (∀ j, ¬p ∣ A.chart (x j)) → (∀ j k, residue p (x j) = residue p (x k)) →
        ∃ y, P y ∧ Real.log p ≤ exceptional y + B ∧ Y.truncated y ≤ B ∧
          Y.ample y ≤ slope * Real.log (M i) + B ∧
          ampleDown y ≤ slope * Real.log (M i) + B ∧
          -base y ≤ C₀ * Real.log (M i) + B

variable {models : HeightDatum → Prop} {M : ℕ → ℕ}

/-- For one fixed fibre power, the height inequality and the diagonal
comparison bound the cost of the prime supplied by the finite argument. -/
theorem DiagonalModel.cost {n d r : ℕ} {σ C₀ : ℝ}
    (Z : DiagonalModel models M n d r σ C₀)
    (hV : TruncatedInequality models) (hlim : Tendsto M atTop atTop)
    (hn : n ≤ 3) (hσ : 0 < σ) (hc : 0 ≤ diagonalCost d r) :
    ∃ B : ℝ, ∃ᶠ i in atTop, diagonalCost d r * σ * Real.log (M i) ≤
      (C₀ + 2) * Real.log (M i) + B := by
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (one_div_pos.mpr Z.pos)
  have hp : 0 < η := by exact_mod_cast hη
  obtain ⟨F, hf⟩ := hV Z.Y Z.allowed η hp
  obtain ⟨G, hg⟩ := Z.relative η hp
  obtain ⟨H, hh⟩ := Z.blowup
  obtain ⟨D, B, hcharts⟩ := Z.charts _ (hf.and (hg.and hh))
  have hX : Tendsto (fun i => (M i : ℝ) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop.comp hlim)
  have hev : ∀ᶠ i in atTop, 1 ≤ M i ∧ (r : ℝ) ≤ (M i : ℝ) ^ σ ∧ 2 ≤ (M i : ℝ) ^ σ ∧
      4 * (2 ^ (2 * D + 2) : ℝ) ^ 3 ≤ (M i : ℝ) ^ σ :=
    (hlim.eventually (eventually_ge_atTop 1)).and
      ((hX.eventually (eventually_ge_atTop _)).and
        ((hX.eventually (eventually_ge_atTop _)).and (hX.eventually (eventually_ge_atTop _))))
  refine ⟨diagonalCost d r * B + 2 * η * B + 2 * B + F + G + H, ?_⟩
  refine (hcharts.and_eventually hev).mono ?_
  rintro i ⟨⟨A, hlift⟩, hM, hr, h2, hlarge⟩
  obtain ⟨p, hprime, hxp, x, hx, hi, htest, hgood, hred⟩ := A.select hn hr h2 hlarge
  obtain ⟨y, ⟨h1, hrel, hbl⟩, he, ht, ha, ha', hb⟩ :=
    hlift p hprime x hx hi htest hgood hred
  have hm : 0 < (M i : ℝ) := by exact_mod_cast (show 0 < M i from hM)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hm σ) hxp.le
  rw [Real.log_rpow hm] at hlog
  have he' := mul_le_mul_of_nonneg_left (hlog.trans he) hc
  have hsmall := mul_le_mul_of_nonneg_right ((lt_div_iff₀ Z.pos).mp hη').le
    (Real.log_natCast_nonneg (M i))
  linarith only [h1, hrel, hbl, he', ht, hb, hsmall, mul_le_mul_of_nonneg_left ha hη.le,
    mul_le_mul_of_nonneg_left ha' hη.le]

/-- Data expected in Section 5 if a positive logarithmic pluricanonical
multiple has a nonzero section. The positive exponent `σ`, relative dimension
`d` and base-height cost `C₀` must be fixed before choosing `r`. -/
def CollisionFamily (models : HeightDatum → Prop) (M : ℕ → ℕ) : Prop :=
  ∃ (n d : ℕ) (σ C₀ : ℝ), n ≤ 3 ∧ 1 ≤ d ∧ 0 < σ ∧
    ∀ᶠ r in atTop, Nonempty (DiagonalModel models M n d r σ C₀)

/-- Numerical contradiction of Proposition 5.2. It is still necessary to
construct the family from an actual section and a geometric support. -/
theorem no_collision_family (hV : TruncatedInequality models) (hlim : Tendsto M atTop atTop) :
    ¬ CollisionFamily models M := by
  rintro ⟨n, d, σ, C₀, hn, hd, hσ, hf⟩
  have ht : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨r, ⟨Z⟩, hr, hr'⟩ := (hf.and ((ht.eventually (eventually_ge_atTop 3)).and
    (ht.eventually (eventually_gt_atTop (2 + (C₀ + 2) / σ))))).exists
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcost : (r : ℝ) - 2 ≤ diagonalCost d r := by
    unfold diagonalCost
    linarith [mul_le_mul_of_nonneg_right hd' (show (0 : ℝ) ≤ r - 1 by linarith)]
  have hgap : 0 < diagonalCost d r * σ - (C₀ + 2) := by
    rw [sub_pos, ← div_lt_iff₀ hσ]
    linarith
  obtain ⟨B, hb⟩ := Z.cost hV hlim hn hσ (by linarith)
  have hlog : Tendsto (fun i => Real.log (M i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)
  obtain ⟨i, hi, hlt⟩ := (hb.and_eventually
    (hlog.eventually (eventually_gt_atTop (B / (diagonalCost d r * σ - (C₀ + 2)))))).exists
  linarith only [hi, (div_lt_iff₀ hgap).mp hlt]

end ModularHyperbolas
