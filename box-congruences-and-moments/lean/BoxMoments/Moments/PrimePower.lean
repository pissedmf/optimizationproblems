module

public import BoxMoments.Moments.Rational
public import BoxMoments.Arithmetic.Orientation

/-!
# Prime-power rational and reciprocal moments

Only the strict partial-coefficient counting ranges are external to this
chain. The constants are uniform in the prime, exponent, shifts, side
lengths, polynomials, orders and complex weights.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p q a : ℕ} {d : ι → ℕ} {ε K : ℝ}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem joint_power (hp : p.Prime) (hq : q = p^a) {m : ι → ℕ}
    (hm : ∀ i, m i ∣ q) {J : Finset ι} (hJ : J.Nonempty) :
    ∃ i ∈ J, joint m J = m i := by
  classical
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image m hJ
  have hex (j : ι) : ∃ b, m j = p^b := by
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (show m j ∣ p^a from hq ▸ hm j)
    exact ⟨b, hb⟩
  choose b hb using hex
  have hd : J.lcm m ∣ m i := by
    apply Finset.lcm_dvd
    intro j hj
    have h := hmax j hj
    rw [hb j, hb i] at h ⊢
    exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp h)
  exact ⟨i, hi, congrArg Nat.cast (Nat.dvd_antisymm hd (dvd_lcm hi))⟩

namespace Orientation

/-- Comparison constant in the application of the partial coefficient test. -/
def loss (ι : Type*) [Fintype ι] : ℝ := (limit ι : ℝ) ^ Fintype.card ι

omit [DecidableEq ι] in
theorem loss_ge_one : 1 ≤ loss ι :=
  one_le_pow₀ (Nat.one_le_cast.mpr (limit_pos (ι := ι)))

/-- A bound on the number of choices of product pieces, depending only on dimension. -/
def pieceCost (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  (Fintype.card (Record ι) : ℝ) ^ Fintype.card ι

end Orientation

/-- Output format of Theorem 7.2. The estimate holds for each feasible
length vector, hence also at a minimizing vector. -/
def RationalBound (d : ι → ℕ) (ε K : ℝ) : Prop :=
  ∀ (p a q : ℕ) [NeZero q], p.Prime → q = p^a → 1 < q →
  ∀ (D : RationalData q d) (c : ι → ZMod q) (b : ι → ℤ) (H : ι → ℕ)
    (s : ι → Finset ℤ) (w : ι → ℤ → ℂ) (L : ι → ℝ),
  (∀ i, s i ⊆ interval (b i) (H i)) →
  (∀ i, ∀ x ∈ s i, IsUnit ((D.P i).eval (x : ZMod q))) →
  (∀ i, ∀ x ∈ s i, IsUnit ((D.Q i).eval (x : ZMod q))) →
  Lengths d H (fun i => addOrderOf (c i)) L →
  mixed s (D.phase c) w ≤ K * volume H ^ ε * (∏ i, sides H i / L i) * weightMass s w

theorem rational_of_tiled (h : Leading.Tiled d (Orientation.loss ι) ε K) :
    RationalBound d ε (Orientation.pieceCost ι * K) := by
  intro p a q inst hp he hq D c b H s w L hs hP hQ hL
  let m (i : ι) := addOrderOf (c i)
  have hm (i : ι) : m i ∣ q := conductor_dvd _
  have hz (i : ι) (x : ℤ) (hx : x ∈ s i) : addOrderOf (D.phase c i x) = m i :=
    D.order_phase c i x (hP i x hx) (hQ i x hx)
  obtain ⟨l, hl⟩ := Orientation.prime_power hp he s (D.phase c) m hm hz
  refine D.moment_of_finite_labels h hq hL.lower hL.upper hs c hQ l ?_ w
  intro v hv
  obtain ⟨σ, hσ⟩ := hl v hv
  refine ⟨σ, fun x hx J hJ => ?_⟩
  obtain ⟨i, hi, hi'⟩ := joint_power hp he hm hJ
  refine (hL.subset J hJ).trans (hi'.le.trans ?_)
  have hloss : (if Orientation.limit ι < p then 1 else Orientation.limit ι ^ Fintype.card ι) ≤
      Orientation.limit ι ^ Fintype.card ι := by
    split
    · exact Nat.pow_pos Orientation.limit_pos
    · exact le_rfl
  have ht := (hσ x hx J i hi).trans (Nat.mul_le_mul_right _ hloss)
  unfold Orientation.loss partialSum
  exact_mod_cast ht

theorem rational_prime_power (hd : ∀ i, 0 < d i) (h : Leading.StrictRanges d) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ RationalBound d ε K := by
  obtain ⟨K, hk⟩ := Leading.tiled_endpoint hd h (Orientation.loss_ge_one (ι := ι)) he
  exact ⟨_, mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hk.nonneg, rational_of_tiled hk⟩

/-- Desired sharp estimate (1.5) on the specified integer supports. -/
def Sharp {q : ℕ} [NeZero q] (s : ι → Finset ℤ) (H : ι → ℕ) (c : ι → ZMod q)
    (w : ι → ℤ → ℂ) (ε K : ℝ) : Prop :=
  mixed s (fun i => reciprocal (c i)) w ≤
    K * volume H ^ ε * scale (sides H) (fun i => addOrderOf (c i)) * weightMass s w

/-- Prime powers, including arbitrary zero and nonunit frequencies. -/
theorem reciprocal_prime_power (h : Leading.StrictRanges (fun _ : ι => 1)) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p a q : ℕ) [NeZero q], p.Prime → q = p^a → 1 < q →
    ∀ (c : ι → ZMod q) (b : ι → ℤ) (H : ι → ℕ) (s : ι → Finset ℤ) (w : ι → ℤ → ℂ),
    (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (b i) (H i)) → Sharp s H c w ε K := by
  obtain ⟨K, hK, hb⟩ := rational_prime_power (fun _ => Nat.one_pos) h he
  refine ⟨K, hK, ?_⟩
  intro p a q inst hp hq hq' c b H s w hh hs
  obtain ⟨L, hl, hcost⟩ := allocate_lcm (sides_ge_one hh) (fun i => addOrderOf_pos (c i))
  unfold Sharp
  rw [← hcost, ← RationalData.inverse_phase]
  refine hb p a q hp hq hq' _ c b H s w L (fun i => (hs i).trans (units_subset _ _ _))
    ?_ ?_ ⟨hl.lower, hl.upper, fun J _ => by rw [budget_one]; exact hl.subset J⟩
  · intro i x _
    simp [RationalData.inverseData]
  · intro i x hx
    simpa [RationalData.inverseData] using (mem_units.mp (hs i hx)).2

end BoxMoments
