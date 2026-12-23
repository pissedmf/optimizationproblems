module

public import BoxMoments.Adelic.Energy
public import BoxMoments.Adelic.Retention

/-!
# From retained exponents to a length allocation

Divide the requested prime powers by the bounded loss at exceptional
primes, rounding upwards. All subsets use the same allocated lengths.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n q : ℕ} {D : ℕ → ℕ} {F : Finset ℕ} {C K ε : ℝ}
  {c : Fin n → ZMod q} {H : Fin n → ℕ} {u : Fin n → ℤ} {s : Fin n → Finset ℤ}
  {L : Fin n → ℝ}

/-- The conductors with just the losses specified in (8.1). -/
def retained (F : Finset ℕ) (c : Fin n → ZMod q) := assemble q (adjusted F (levels c))

def request (F : Finset ℕ) (c : Fin n → ZMod q) (D : ℕ → ℕ)
    (p : ℕ) (J : Finset (Fin n)) :=
  p^(J.sup (adjusted F (levels c) p)) ⌈/⌉ D p

/-- The extra input needed at primes where all levels are to be retained.
It concerns high subsums only. -/
def Aligned (F : Finset ℕ) (c : Fin n → ZMod q) (D : ℕ → ℕ) (E : Finset (Fin n → ℤ)) :=
  ∀ p ∈ q.primeFactors, p ∈ F → ∀ J : Finset (Fin n), TiedHigh (levels c p) (J.sup (levels c p)) →
    ∀ x ∈ E, p^(J.sup (levels c p)) ≤ D p * addOrderOf (part (localCoeff c p) J x)

theorem request_le {p : ℕ} (hD : 1 ≤ D p) (J : Finset (Fin n)) :
    p^(J.sup (adjusted F (levels c) p)) ≤ D p * request F c D p J :=
  (ceilDiv_le_iff_le_mul (show 0 < D p from hD)).mp le_rfl

theorem request_zero {p : ℕ} (hD : 1 ≤ D p) (J : Finset (Fin n))
    (hz : J.sup (levels c p) = 0) : request F c D p J = 1 := by
  have h : J.sup (adjusted F (levels c) p) = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.sup_le fun i hi => (adjusted_le _ _ _ i).trans
      (le_sup hi)).trans hz.le)
  have he := request_le (F := F) (c := c) hD J
  rw [h, pow_zero] at he
  apply le_antisymm
  · rw [request, h, pow_zero, ceilDiv_le_iff_le_mul (show 0 < D p from hD), mul_one]
    exact hD
  · by_contra! h0
    rw [show request F c D p J = 0 by omega, mul_zero] at he
    omega

theorem request_half {p : ℕ} (hp : p.Prime) (hD : 1 ≤ D p) (J : Finset (Fin n)) :
    p^(J.sup (levels c p)) ≤ (D p * request F c D p J)^2 := by
  refine le_trans ?_ (Nat.pow_le_pow_left (request_le hD J) 2)
  rw [← pow_mul, mul_comm _ 2]
  exact Nat.pow_le_pow_right hp.pos (Finset.sup_le fun i hi =>
    (adjusted_half _ _ _ i).trans (Nat.mul_le_mul_left _ (le_sup hi)))

theorem request_capacity (hl : Feasible (sides H) (joint (retained F c)) L)
    (hD : ∀ p ∈ q.primeFactors, 1 ≤ D p)
    (hd : ((∏ p ∈ q.primeFactors, D p : ℕ) : ℝ) ≤ C) (J : Finset (Fin n)) :
    vol L J ≤ C * ((∏ p ∈ q.primeFactors, request F c D p J : ℕ) : ℝ) := by
  let g := adjusted F (levels c)
  have hp : 0 < ∏ p ∈ q.primeFactors, p^(J.sup (g p)) :=
    prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  have hz : ∀ i ∈ J, retained F c i ∣ ∏ p ∈ q.primeFactors, p^(J.sup (g p)) :=
    fun i hi => prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (le_sup hi))
  have hr := prod_le_prod (s := q.primeFactors) (fun p h =>
    request_le (c := c) (F := F) (hD p h) J)
  rw [prod_mul_distrib] at hr
  refine (hl.subset J).trans ((joint_dvd_le hp hz).trans ((Nat.cast_le.mpr hr).trans ?_))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem request_available [NeZero q]
    (hD : ∀ p ∈ q.primeFactors, 1 ≤ D p) (h : Aligned F c D (box s))
    {p : ℕ} (hpp : p ∈ q.primeFactors) (J : Finset (Fin n)) {x : Fin n → ℤ}
    (hx : x ∈ box s) (hu : ∀ i, IsUnit (x i : ZMod q)) :
    request F c D p J ≤
      p^precision (levels c p) (exponent p (part (localCoeff c p) J x)) J := by
  have hp := Nat.prime_of_mem_primeFactors hpp
  have hu' (i : Fin n) := component_unit p (hu i)
  have ho := local_order c p hpp
  have hd : 0 < D p := hD p hpp
  rw [request, ceilDiv_le_iff_le_mul hd]
  by_cases hf : p ∈ F
  · have had : adjusted F (levels c) p = levels c p := by ext; simp [adjusted, hf]
    rw [had]
    rcases precision_cases (J := J) hp ho hu' rfl with he | ⟨ht, _⟩
    · exact (Nat.pow_le_pow_right hp.pos he).trans (Nat.le_mul_of_pos_left _ hd)
    · refine (h p hpp hf J ht x hx).trans (Nat.mul_le_mul_left _ ?_)
      rw [(exponent_spec hp _).2]
      exact Nat.pow_le_pow_right hp.pos (le_max_left _ _)
  · have had : adjusted F (levels c) p = fun i => keep (levels c p) (levels c p i) := by
      ext; simp [adjusted, hf]
    rw [had]
    exact (Nat.pow_le_pow_right hp.pos (keep_precision hp ho hu' J)).trans
      (Nat.le_mul_of_pos_left _ hd)

theorem on_units (hs : ∀ i, s i ⊆ units q (u i) (H i)) (x : Fin n → ℤ)
    (hx : x ∈ box s) (i : Fin n) : IsUnit (x i : ZMod q) :=
  (mem_units.mp (hs i (mem_box.mp hx i))).2

theorem design [NeZero q] (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hl : Feasible (sides H) (joint (retained F c)) L)
    (hD : ∀ p ∈ q.primeFactors, 1 ≤ D p)
    (hd : ((∏ p ∈ q.primeFactors, D p : ℕ) : ℝ) ≤ C)
    (h : Aligned F c D (box s)) :
    Design (box s) q.primeFactors q.factorization (localCoeff c) (levels c) D
      (request F c D) (∏ i, H i) L C := by
  refine ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp, local_order c,
    fun p _ x hx i => component_unit p (on_units hs x hx i), hD, hd, ?_,
    request_capacity hl hD hd,
    fun _ hp => request_half (Nat.prime_of_mem_primeFactors hp) (hD _ hp),
    fun _ hp => request_zero (hD _ hp),
    fun _ hp J x hx => request_available hD h hp J hx (on_units hs x hx)⟩
  intro J
  rw [volume_cast]
  refine (vol_mono hl.lower (subset_univ J)).trans ?_
  exact prod_le_prod₀ (fun i _ => zero_le_one.trans (hl.lower i)) (fun i _ => hl.upper i)

def Bound [NeZero q] (F : Finset ℕ) (s : Fin n → Finset ℤ) (H : Fin n → ℕ)
    (c : Fin n → ZMod q) (w : Fin n → ℤ → ℂ) (ε K : ℝ) : Prop :=
  mixed s (fun i => reciprocal (c i)) w ≤
    K * volume H ^ ε * scale (sides H) (retained F c) * weightMass s w

theorem aligned_bound [NeZero q] (hb : EnergyBound n C ε K) (hq : 1 < q)
    (hs : ∀ i, s i ⊆ units q (u i) (H i)) (hH : ∀ i, 0 < H i)
    (hD : ∀ p ∈ q.primeFactors, 1 ≤ D p)
    (hd : ((∏ p ∈ q.primeFactors, D p : ℕ) : ℝ) ≤ C)
    (h : Aligned F c D (box s)) (w : Fin n → ℤ → ℂ) :
    Bound F s H c w ε K := by
  obtain ⟨L, hl, he⟩ := allocate_lcm (sides_ge_one hH) (assemble_pos q (adjusted F (levels c)))
  unfold Bound retained
  rw [mixed_profile, ← he]
  refine hb (design hs hl hD hd h) hq (fun p _ => Nat.ordProj_dvd _ p) ?_ hH
    (u := u) (Subset.refl _) ?_ hl.lower hl.upper w
  · intro x hx p _
    exact project_part c p univ x (on_units hs x hx)
  · intro x hx
    exact mem_box.mpr fun i => (mem_units.mp (hs i (mem_box.mp hx i))).1

theorem empty_aligned (c : Fin n → ZMod q) (s : Fin n → Finset ℤ) :
    Aligned ∅ c (fun _ => 1) (box s) :=
  fun _ _ hp => (notMem_empty _ hp).elim

/-- Theorem 8.1 with no exceptional primes. All moduli and coefficients
are allowed. There is no sign-alignment hypothesis. -/
theorem all_conductors [NeZero n] (hs : Leading.StrictRanges (fun _ : Fin n => 1))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      Bound ∅ s H c w ε K := by
  obtain ⟨K, hk, hb⟩ := energy_bound (le_refl 1) hs he
  exact ⟨K, hk, fun _ _ hq c _ _ s w hh ht =>
    aligned_bound hb hq ht hh (fun _ _ => le_rfl) (by simp) (empty_aligned c s) w⟩

/-- Every prime at which a high tied level occurs has been selected. -/
def Full (F : Finset ℕ) (c : Fin n → ZMod q) : Prop :=
  ∀ p ∈ q.primeFactors, ∀ t, TiedHigh (levels c p) t → p ∈ F

theorem full_retained [NeZero q] (h : Full F c) :
    retained F c = fun i => addOrderOf (c i) := by
  rw [← assemble_levels c]
  funext i
  unfold retained assemble
  refine prod_congr rfl fun p hp => ?_
  by_cases hf : p ∈ F
  · simp [adjusted, hf]
  · simp [adjusted, hf, keep_eq (b := levels c p) (fun t ht => hf (h p hp t ht))]

theorem cube_free_full [NeZero q] (c : Fin n → ZMod q) (h : ∀ p : ℕ, p.Prime → ¬p^3 ∣ q) :
    Full ∅ c := by
  intro p hp t ht
  obtain ⟨hle, i, _, _, hi, _⟩ := ht
  have h3 : 3 ≤ q.factorization p := hle.trans (hi.ge.trans (levels_le c p i))
  exact (h p (Nat.prime_of_mem_primeFactors hp)
    ((pow_dvd_pow p h3).trans (Nat.ordProj_dvd q p))).elim

end BoxMoments.Adelic
