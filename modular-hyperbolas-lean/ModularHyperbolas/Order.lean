module

public import ModularHyperbolas.LargeR
public import ModularHyperbolas.Contact

/-!
# From contact profiles to component orders

We formalize the finite argument in Proposition 9.1 and the passage to the
coefficientwise inequality of Section 10. The input for each group of sites is
a family of depths as in Lemma 8.1. The separate hypothesis `Motion` is the
weighted estimate from Section 9. Constructing these data from the algebraic
curves and proving that estimate are geometric steps outside this module.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Order

open Finset Anchors

variable {α : Type*}

/-- Contact data on one parameter line. Root indices allow repeated roots.
Depth zero between discs makes the sum over all partners equal to the sum
over partners in the same disc. Only the marked sites in the group are used. -/
structure Profile (α : Type*) where
  X : Type
  D : Contact.Depth X
  n : ℕ
  root : Fin n → X
  z : α → X

namespace Profile

variable (p : Profile α)

/-- The root budget and reachability of the target at every marked site. -/
def Valid (T : Finset α) (E : ℕ) (m : ℝ) : Prop :=
  p.n ≤ E ∧ ∀ i ∈ T, m ≤ ∑ a, p.D.val (p.z i) (p.root a)

/-- First depth reaching height `m`. The fallback is only used outside the
domain of positive reachable heights. -/
def threshold (m : ℝ) (i : α) : ℝ :=
  if h : 0 < m ∧ m ≤ ∑ a, p.D.val (p.z i) (p.root a) then
    (Contact.exists_threshold p.D (p.z i) p.root h.1 h.2).choose
  else 0

/-- The threshold is positive and hits the target for the first time. -/
theorem threshold_spec {T : Finset α} {E : ℕ} {m : ℝ} (hm : 0 < m)
    (hv : p.Valid T E m) {i : α} (hi : i ∈ T) :
    0 < p.threshold m i ∧
    (∑ a, min (p.threshold m i) (p.D.val (p.z i) (p.root a))) = m ∧
    ∀ t < p.threshold m i, (∑ a, min t (p.D.val (p.z i) (p.root a))) < m := by
  have h := (Contact.exists_threshold p.D (p.z i) p.root hm (hv.2 i hi)).choose_spec
  rw [threshold, dite_eq_left ⟨hm, hv.2 i hi⟩]
  exact ⟨h.1, h.2.2⟩

/-- The full contribution of site `i` moved with partners `P` held fixed. -/
def score (m : ℝ) (i : α) (P : Finset α) : ℝ :=
  p.threshold m i + ∑ j ∈ P, min (p.threshold m i) (p.D.val (p.z i) (p.z j))

/-- A group has at least one mark satisfying the score bound. -/
theorem exists_good [DecidableEq α] {T : Finset α} {E : ℕ} {m : ℝ}
    (hne : T.Nonempty) (hm : 0 < m) (hv : p.Valid T E m) :
    ∃ i ∈ T, m * #T / E ≤ p.score m i (T.erase i) := by
  have : Nonempty T := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := Contact.exists_score p.D
    (fun i : T => p.z i) p.root (fun i : T => p.threshold m i)
    (fun i => (p.threshold_spec hm hv i.prop).1.le) hm
    (E := E) (by simpa using hv.1) (fun i => (p.threshold_spec hm hv i.prop).2.1)
  refine ⟨i, i.prop, ?_⟩
  rw [Fintype.card_coe, sum_erase_eq_sub (mem_univ i),
    sum_coe_sort T (fun j => min (p.threshold m i) (p.D.val (p.z i) (p.z j)))] at hi
  rw [score, sum_erase_eq_sub i.prop]
  exact hi

end Profile

variable [DecidableEq α]

/-- Each moving site is accompanied by exactly `A - 1` sites in `J`. -/
def Partners (S J : Finset α) (A : ℕ) (P : α → Finset α) : Prop :=
  ∀ i ∈ S \ J, P i ⊆ J ∧ #(P i) = A - 1

/-- Sum in the weighted Gauss estimate, allowing a different curve for each group. -/
def total (S J : Finset α) (m : ℝ) (curve : Finset α → Profile α)
    (P : α → Finset α) : ℝ :=
  ∑ i ∈ S \ J, (curve (insert i (P i))).score m i (P i)

/-- The coefficient `R_r` of Section 9, with subtraction in the reals. -/
def rate (A E r : ℕ) : ℝ :=
  ((r : ℝ) - budget A r) * (A / (E : ℝ))

/-- Simultaneous selection in Proposition 9.1. For each moving site a whole
row score is available with only the chosen fixed sites as partners. -/
theorem select_partners (S : Finset α) (A E : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    {m : ℝ} (hm : 0 < m) (curve : Finset α → Profile α)
    (hv : ∀ T ∈ S.powersetCard A, (curve T).Valid T E m) :
    ∃ J ⊆ S, #J ≤ budget A #S ∧ ∃ P : α → Finset α, Partners S J A P ∧
      (∀ i ∈ S \ J, m * A / E ≤ (curve (insert i (P i))).score m i (P i)) ∧
      m * rate A E #S ≤ total S J m curve P := by
  let good (T : Finset α) (i : α) := m * A / E ≤ (curve T).score m i (T.erase i)
  have hg : ∀ T ∈ S.powersetCard A, ∃ i ∈ T, good T i := by
    intro T hT
    have hcard := (mem_powersetCard.mp hT).2
    have hne : T.Nonempty := card_pos.mp (by omega)
    simpa only [good, hcard] using (curve T).exists_good hne hm (hv T hT)
  obtain ⟨J, hJS, hsize, hJ⟩ := fixed_sites_within_budget S A hA hr good hg
  have hselect : ∀ i : α, ∃ K : Finset α, i ∈ S \ J →
      K ⊆ J ∧ #K = A - 1 ∧ m * A / E ≤ (curve (insert i K)).score m i K := by
    intro i
    by_cases hi : i ∈ S \ J
    · obtain ⟨hiS, hiJ⟩ := mem_sdiff.mp hi
      obtain ⟨K, hKJ, hK, hk⟩ := hJ i hiS hiJ
      have hiK : i ∉ K := fun h => hiJ (hKJ h)
      unfold good at hk
      rw [erase_insert hiK] at hk
      exact ⟨K, fun _ => ⟨hKJ, hK, hk⟩⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose P hP using hselect
  refine ⟨J, hJS, hsize, P, fun i hi => ⟨(hP i hi).1, (hP i hi).2.1⟩,
    fun i hi => (hP i hi).2.2, ?_⟩
  calc
    m * rate A E #S = ((#S : ℝ) - budget A #S) * (m * A / E) := by unfold rate; ring
    _ ≤ (#(S \ J) : ℝ) * (m * A / E) := by
      rw [card_sdiff_of_subset hJS, Nat.cast_sub (card_le_card hJS)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hsize) _)
        (by positivity)
    _ = ∑ _i ∈ S \ J, m * A / E := by rw [sum_const, nsmul_eq_mul]
    _ ≤ total S J m curve P := sum_le_sum fun i hi => (hP i hi).2.2

/-- The input from the weighted Gauss estimate. The bound `v/k + 1`
is the same for every choice of moving sites and fixed partners. -/
def Motion (S : Finset α) (A : ℕ) (m : ℝ) (curve : Finset α → Profile α)
    (v : ℝ) (k : ℕ) : Prop :=
  ∀ J ⊆ S, ∀ P : α → Finset α, Partners S J A P → total S J m curve P ≤ v / k + 1

/-- The trial contribution before taking the weights to the thresholds. -/
def weightedTotal (S J : Finset α) (curve : Finset α → Profile α)
    (P : α → Finset α) (b : α → ℝ) : ℝ :=
  ∑ i ∈ S \ J, (b i + ∑ j ∈ P i,
    min (b i) ((curve (insert i (P i))).D.val
      ((curve (insert i (P i))).z i) ((curve (insert i (P i))).z j)))

/-- The coefficient estimate at positive weights strictly below the first
thresholds. In the notation of Section 9 the right side is `v(c(0))`. -/
def StrictMotion (S : Finset α) (A : ℕ) (m : ℝ) (curve : Finset α → Profile α)
    (v : ℝ) (k : ℕ) : Prop :=
  ∀ J ⊆ S, ∀ P : α → Finset α, Partners S J A P →
    ∀ b : α → ℝ, (∀ i ∈ S \ J, 0 < b i ∧ b i < (curve (insert i (P i))).threshold m i) →
      k * weightedTotal S J curve P b ≤ v + k

open Filter Topology in
/-- Pass from the strict-weight coefficient estimate to the motion inequality.
All weights tend to their respective first thresholds along a common scaling. -/
theorem motion_of_strict (S : Finset α) (A E : ℕ) (hA : 1 ≤ A)
    {m : ℝ} (hm : 0 < m) (curve : Finset α → Profile α)
    (hv : ∀ T ∈ S.powersetCard A, (curve T).Valid T E m)
    (v : ℝ) (k : ℕ) (hk : 0 < k) (h : StrictMotion S A m curve v k) :
    Motion S A m curve v k := by
  intro J hJS P hP
  let β (i : α) := (curve (insert i (P i))).threshold m i
  have hβ : ∀ i ∈ S \ J, 0 < β i := by
    intro i hi
    obtain ⟨hiS, hiJ⟩ := mem_sdiff.mp hi
    obtain ⟨hsub, hcard⟩ := hP i hi
    have hiP : i ∉ P i := fun h' => hiJ (hsub h')
    have hT : insert i (P i) ∈ S.powersetCard A :=
      mem_powersetCard.mpr ⟨insert_subset hiS (hsub.trans hJS), by
        rw [card_insert_of_notMem hiP, hcard, Nat.sub_add_cancel hA]⟩
    exact ((curve _).threshold_spec hm (hv _ hT) (mem_insert_self _ _)).1
  let f (t : ℝ) := weightedTotal S J curve P (fun i => t * β i)
  have hf : Continuous f := by
    unfold f weightedTotal
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_id.mul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (continuous_id.mul continuous_const).min continuous_const)
  have hf1 : f 1 = total S J m curve P := by simp only [f, weightedTotal, β, one_mul,
    total, Profile.score]
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (total S J m curve P)) :=
    (hf.tendsto' _ _ hf1).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← div_self hk'.ne', ← add_div, le_div_iff₀ hk', mul_comm]
  exact h J hJS P hP (fun i => t * β i) fun i hi =>
    ⟨mul_pos ht.1 (hβ i hi), mul_lt_of_lt_one_left (hβ i hi) ht.2⟩

/-- Proposition 9.1, given the profiles and the estimate for independent motions. -/
theorem component_order (S : Finset α) (A E : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    {m : ℝ} (hm : 0 < m) (curve : Finset α → Profile α)
    (hv : ∀ T ∈ S.powersetCard A, (curve T).Valid T E m)
    (v : ℝ) (k : ℕ) (hmo : Motion S A m curve v k) :
    m * rate A E #S ≤ v / k + 1 := by
  obtain ⟨J, hJS, _, P, hP, _, hl⟩ := select_partners S A E hA hr hm curve hv
  exact hl.trans (hmo J hJS P hP)

/-- Coefficientwise comparison in Section 10. The order function and the
multiplicity function are fixed, but each component `w` of positive
multiplicity may use its own profiles, partners and motions. -/
theorem divisor_bound {W : Type*} (S : Finset α) (A E : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    (mult : W → ℕ) (v : W → ℝ) (k : ℕ) (heff : ∀ w, 0 ≤ v w)
    (hdata : ∀ w, 0 < mult w → ∃ curve : Finset α → Profile α,
      (∀ T ∈ S.powersetCard A, (curve T).Valid T E (mult w)) ∧
      Motion S A (mult w) curve (v w) k) :
    ∀ w, (rate A E #S - 1) * mult w ≤ v w / k := by
  intro w
  by_cases hm : 0 < mult w
  · obtain ⟨curve, hv, hmo⟩ := hdata w hm
    have hm' : (1 : ℝ) ≤ mult w := by exact_mod_cast (show 1 ≤ mult w from hm)
    have ho := component_order S A E hA hr (m := mult w) (by positivity) curve hv (v w) k hmo
    linarith
  · rw [Nat.eq_zero_of_not_pos hm, Nat.cast_zero, mul_zero]
    exact div_nonneg (heff w) (by positivity)

/-- The componentwise divisor inequality directly from strict-weight comparisons.
The fixed sites may depend on the component but the scaled order function is common. -/
theorem divisor_bound_of_strict {W : Type*}
    (S : Finset α) (A E : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    (mult : W → ℕ) (v : W → ℝ) (k : ℕ) (hk : 0 < k) (heff : ∀ w, 0 ≤ v w)
    (hdata : ∀ w, 0 < mult w → ∃ curve : Finset α → Profile α,
      (∀ T ∈ S.powersetCard A, (curve T).Valid T E (mult w)) ∧
      StrictMotion S A (mult w) curve (v w) k) :
    ∀ w, (rate A E #S - 1) * mult w ≤ v w / k := by
  apply divisor_bound S A E hA hr mult v k heff
  intro w hw
  obtain ⟨curve, hv, hmo⟩ := hdata w hw
  exact ⟨curve, hv, motion_of_strict S A E hA (by positivity) curve hv (v w) k hk hmo⟩

end ModularHyperbolas.Order
