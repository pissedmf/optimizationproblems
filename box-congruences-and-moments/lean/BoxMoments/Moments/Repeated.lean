module

public import BoxMoments.Arithmetic.Repeated
public import BoxMoments.Arithmetic.Subpower
public import BoxMoments.Analysis.Powers
public import BoxMoments.Moments.Rational

/-!
# Repeated and equal-length unit-frequency sums at all moduli

The same-real-weight convention is unnecessary. We use the original
integer supports through the divisor reduction, with absolute amplitudes
only when bounding the collisions from above.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Repeated

variable {q k H : ℕ} [NeZero q] {a : ℤ} {s : Finset ℤ} {c : ZMod q} {ε K η : ℝ}

/-- Natural loss for k repeats. -/
def cost (q H k : ℕ) : ℝ := max 1 ((H : ℝ)^k / q)

theorem cost_pos (q H k : ℕ) : 0 < cost q H k := zero_lt_one.trans_le (le_max_left _ _)

theorem cost_reduce {r : ℕ} (h : r = q ∨ H ^ k ≤ r) (hr : 0 < r) :
    cost r H k ≤ cost q H k := by
  rcases h with rfl | h
  · exact le_rfl
  · have he : (H : ℝ)^k ≤ r := by exact_mod_cast h
    have hp : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [cost, max_eq_left ((div_le_one hp).mpr he)]
    exact le_max_left _ _

theorem volume_const (k H : ℕ) : volume (fun _ : Fin k => H) = (H : ℝ)^k := by
  simp [volume, vol, sides]

/-- Bounds a monochromatic repeat using a common record for every tuple. -/
theorem same_label (hk : 0 < k) (hq : 1 < q) (hH : 0 < H)
    (h : Leading.Tiled (fun _ : Fin k => 1) (k.factorial : ℝ) η K)
    (hc : IsUnit c) (hs : s ⊆ units q a H) (w : ℤ → ℂ)
    (v : Label q k) (hv : ∀ x ∈ s, label hk (reciprocal c x) = v) :
    evenMoment k (wave s (reciprocal c) w) ≤
      K * ((H : ℝ)^k)^η * cost q H k * mass s w ^ k := by
  let H' (_ : Fin k) := H
  let s' (_ : Fin k) := s
  let c' (_ : Fin k) := c
  obtain ⟨L, hL, heq⟩ := allocate_lcm (H := sides H') (m := fun _ => q)
    (sides_ge_one fun _ => hH) (fun _ => NeZero.pos q)
  have hcost : (∏ i, sides H' i / L i) = cost q H k := by
    rw [heq, scale_const (sides_ge_one (fun _ => hH)) (NeZero.pos q)]
    exact congrArg (fun u : ℝ => max 1 (u / q)) (volume_const k H)
  have hu (i : Fin k) (x : ℤ) (hx : x ∈ s' i) : IsUnit (x : ZMod q) :=
    (mem_units.mp (hs hx)).2
  have hprec (x : Fin k → ℤ) (hx : x ∈ box s') :
      Precise (fun _ => 1) L (k.factorial : ℝ) (fun _ => reciprocal c) x := by
    intro J hJ
    rw [budget_one]
    have hvol := hL.subset J
    rw [joint_const q hJ] at hvol
    refine hvol.trans ?_
    have hn : J.card ≤ k := by simpa using J.card_le_univ
    have ht := order_lower hk J hJ hn (fun i => reciprocal c (x i))
      (fun i _ => hc.mul (unit_inverse (hu i _ (mem_box.mp hx i)))) v
      (fun i _ => hv _ (mem_box.mp hx i))
    unfold partialSum
    exact_mod_cast ht
  have ht := (RationalData.inverseData q).fibre_bound (H := H') h hq hL.lower hL.upper
    (s := s') (a := fun _ => a) (fun _ => hs.trans (units_subset _ _ _)) c'
    (by simpa only [RationalData.inverseData, Polynomial.eval_X] using hu)
    (by rw [RationalData.inverse_phase]; exact hprec)
  rw [RationalData.inverse_phase, hcost] at ht
  have hm := mixed_of_fibres s' (fun _ => reciprocal c) (fun _ => w) ht
  unfold s' H' at hm
  rwa [repeated_mixed, volume_const, repeated_mass] at hm

/-- The exact loss before absorbing the number of pieces. -/
def factor (k : ℕ) := (Fintype.card (Mark k) : ℝ) ^ (2*k-1)

theorem factor_ge_one (k : ℕ) : 1 ≤ factor k := by
  apply one_le_pow₀
  exact Nat.one_le_cast.mpr Fintype.card_pos

omit [NeZero q] in
theorem piece_cost (s : Finset ℤ) (l : ℤ → Label q k) :
    ((s.image l).card : ℝ)^(2*k-1) ≤ factor k ^ q.primeFactors.card := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (s.image l))
  have he : (Fintype.card (Label q k) : ℝ) ^ (2*k-1) = factor k ^ q.primeFactors.card := by
    unfold Label factor
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ← pow_mul, ← pow_mul,
      mul_comm q.primeFactors.card]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans_eq he

theorem before_absorption (hk : 0 < k) (hq : 1 < q) (hH : 0 < H)
    (h : Leading.Tiled (fun _ : Fin k => 1) (k.factorial : ℝ) η K)
    (hc : IsUnit c) (hs : s ⊆ units q a H) (w : ℤ → ℂ) :
    evenMoment k (wave s (reciprocal c) w) ≤
      factor k ^ q.primeFactors.card * (K * ((H : ℝ)^k)^η * cost q H k) * mass s w ^ k := by
  let l (x : ℤ) := label hk (reciprocal c x)
  have hb : 0 ≤ K * ((H : ℝ)^k)^η * cost q H k :=
    mul_nonneg (mul_nonneg h.nonneg (by positivity)) (cost_pos _ _ _).le
  have hw := mass_nonneg s w
  refine (evenMoment_combine hk s l (reciprocal c) w hb ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (piece_cost s l) hb) (by positivity))
  intro v _
  exact same_label hk hq hH h hc ((filter_subset _ _).trans hs) w v
    (fun _ hx => (mem_filter.mp hx).2)

/-- Uniform normalized estimate, with arbitrary subsets of unit inputs. -/
def Estimate (k : ℕ) (ε K : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (a : ℤ) (H : ℕ), 0 < H →
    ∀ (s : Finset ℤ), s ⊆ units q a H → ∀ c : ZMod q, IsUnit c → ∀ w : ℤ → ℂ,
    evenMoment k (wave s (reciprocal c) w) ≤ K * (H : ℝ)^ε * cost q H k * mass s w ^ k

theorem polynomial_modulus (hk : 0 < k) (he : 0 < ε)
    (h : Leading.Tiled (fun _ : Fin k => 1) (k.factorial : ℝ) (ε / 2 / k) K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (a : ℤ) (H : ℕ), 0 < H →
      (q.Prime ∨ q ≤ (H^k)^2) → ∀ (s : Finset ℤ), s ⊆ units q a H →
      ∀ c : ZMod q, IsUnit c → ∀ w : ℤ → ℂ,
      evenMoment k (wave s (reciprocal c) w) ≤ D * (H : ℝ)^ε * cost q H k * mass s w ^ k := by
  obtain ⟨D, hD, hd⟩ := bounded_or_prime (factor_ge_one k) (half_pos he)
    (show 0 < k*2 by omega)
  have hd0 := zero_lt_one.trans_le hD
  have hK := h.nonneg
  refine ⟨D * K, by positivity, ?_⟩
  intro q inst hq a H hh hsize s hs c hc w
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht := hd q H (NeZero.pos _) hh (by rwa [pow_mul])
  have hpow : ((H : ℝ)^k) ^ (ε / 2 / k) = (H : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hk'.ne']
  have hp : (0 : ℝ) < H := by exact_mod_cast hh
  have ht' := before_absorption hk hq hh h hc hs w
  rw [hpow] at ht'
  refine ht'.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mass_nonneg _ _) _))
  refine (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (mul_nonneg hK (by positivity)) (cost_pos _ _ _).le)).trans_eq ?_
  have heq : (H : ℝ)^ε = (H : ℝ)^(ε/2) * (H : ℝ)^(ε/2) := by
    rw [← Real.rpow_add hp, add_halves]
  rw [heq]
  ring

theorem all_moduli (hk : 0 < k) (he : 0 < ε)
    (h : Leading.StrictRanges (fun _ : Fin k => 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ Estimate k ε K := by
  have : NeZero k := ⟨hk.ne'⟩
  have hc : 1 ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  obtain ⟨K, hK⟩ := Leading.tiled_endpoint (fun _ => Nat.one_pos) h hc
    (show 0 < ε / 2 / k by positivity)
  obtain ⟨D, hD, hd⟩ := polynomial_modulus hk he hK
  refine ⟨D, hD, ?_⟩
  intro q inst hq a H hh s hs c huv w
  obtain ⟨r, hr, hr1, hrs, hreq⟩ := select_modulus (U := H^k) hq
  have : NeZero r := ⟨by omega⟩
  let f := ZMod.castHom hr (ZMod r)
  have hu (x : ℤ) (hx : x ∈ s) : IsUnit (x : ZMod q) := (mem_units.mp (hs hx)).2
  have hs' : s ⊆ units r a H := by
    intro x hx
    exact mem_units.mpr ⟨(mem_units.mp (hs hx)).1, by simpa only [map_intCast] using (hu x hx).map f⟩
  refine (evenMoment_reduce hr s hu c w).trans ?_
  have ht := hd r hr1 a H hh hrs s hs' (f c) (huv.map f) (absolute w)
  rw [mass_absolute] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_reduce hreq (NeZero.pos r)) (by positivity))
      (pow_nonneg (mass_nonneg _ _) _))

theorem independent_equal_lengths (hk : 0 < k) (h : Estimate k ε K) (hq : 1 < q) (hH : 0 < H)
    (a : Fin k → ℤ) (s : Fin k → Finset ℤ) (hs : ∀ i, s i ⊆ units q (a i) H)
    (c : Fin k → ZMod q) (hc : ∀ i, IsUnit (c i)) (w : Fin k → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) w ≤ K * (H : ℝ)^ε * cost q H k * weightMass s w :=
  mixed_of_even hk _ _ _ fun i => h q hq (a i) H hH _ (hs i) (c i) (hc i) (w i)

/-- Unnormalized version printed below Theorem 1.4. -/
theorem unnormalized (hK : 0 ≤ K) (h : Estimate k ε K) (hq : 1 < q) (hH : 0 < H)
    (hs : s ⊆ units q a H) (hc : IsUnit c) (w : ℤ → ℂ) :
    ∑ u, ‖wave s (reciprocal c) w u‖ ^ (2*k) ≤
      K * ((q : ℝ) + (H : ℝ)^k) * (H : ℝ)^ε * mass s w ^ k := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht := h q hq a H hH s hs c hc w
  rw [evenMoment, div_le_iff₀ hp] at ht
  have hb : cost q H k * (q : ℝ) ≤ q + (H : ℝ)^k := by
    rw [cost, max_mul_of_nonneg _ _ hp.le, one_mul, div_mul_cancel₀ _ hp.ne']
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hp.le)
  refine ht.trans ?_
  have hm := mass_nonneg s w
  calc
    _ = K * (cost q H k * (q : ℝ)) * (H : ℝ)^ε * mass s w ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hK) (by positivity)) (by positivity)

/-- Lower bound for the repeated inverse sumset in the form free of division. -/
theorem inverse_sumset (h : Estimate k ε K) (hq : 1 < q) (hH : 0 < H)
    (hs : s ⊆ units q a H) (hne : s.Nonempty) (hc : IsUnit c) :
    (s.card : ℝ)^k ≤ (((box (fun _ : Fin k => s)).image
      (total (fun _ => reciprocal c))).card : ℝ) * (K * (H : ℝ)^ε * cost q H k) := by
  have ht := h q hq a H hH s hs c hc (fun _ => 1)
  rw [← repeated_mixed, ← repeated_mass] at ht
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    mixed_sumset (fun _ : Fin k => s) (fun _ => reciprocal c) ht (fun _ => hne)

end BoxMoments.Repeated
