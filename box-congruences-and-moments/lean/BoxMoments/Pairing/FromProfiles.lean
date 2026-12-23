module

public import BoxMoments.Pairing.Classes

/-!
# From the single restricted profile to a moment on a tile

All finite losses are displayed. Only the two ordered restricted-profile
estimates enter. Each keeps a single target depth and two input classes.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q : ℕ} [NeZero q] {c d : ZMod q} {s t S T : Finset ℤ} {K : ℝ}

/-- A profile bound on two fixed classes for one depth pair. -/
def EstimateAt (S T : Finset ℤ) (c d : ZMod q) (a b : ℕ) (K : ℝ) :=
  ∀ s ⊆ S, ∀ t ⊆ T, InClass s (Nat.lcm a b) →
    InClass t (Nat.lcm a b) → ∀ E ⊆ onLevel (reciprocal c) (reciprocal d) s t a,
    ∀ w v, twoNorm univ (profile E (phase c d) (absolute (pairWeight w v))) ≤
      K * (twoNorm s w * twoNorm t v)

/-- The restricted-profile conclusion needed from Proposition 10.2. -/
def LocalEstimate (S T : Finset ℤ) (c d : ZMod q) (K : ℝ) :=
  ∀ a b, Ordered c d a b → EstimateAt S T c d a b K

theorem EstimateAt.restricted {a b : ℕ} (h : EstimateAt S T c d a b K)
    (ho : ClassData c d a b) (hs : s ⊆ S) (ht : t ⊆ T)
    (hu : ∀ x ∈ s, IsUnit (x : ZMod q)) (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (w v : ℤ → ℂ) :
    Restricted s t (onLevel (reciprocal c) (reciprocal d) s t a) (phase c d)
      (firstLabel (reciprocal c) a b) (secondLabel (reciprocal d) a b) w v K := by
  intro i j
  refine h _ ((filter_subset _ _).trans hs) _ ((filter_subset _ _).trans ht)
    (ho.first_class hu i) (ho.second_class hv j) _ ?_ w v
  intro z hz
  obtain ⟨hz,hl⟩ := mem_filter.mp hz
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst hl⟩,
    mem_filter.mpr ⟨hy,congrArg Prod.snd hl⟩⟩, hd⟩

theorem reading_of_local (hf : Full c d) (hs : s ⊆ S) (ht : t ⊆ T)
    (hu : ∀ x ∈ s, IsUnit (x : ZMod q)) (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (he : ∀ a b, (cell (reciprocal c) (reciprocal d) s t a b).Nonempty → Nat.gcd a b ∣ 2)
    (h : LocalEstimate S T c d K) (w v : ℤ → ℂ) :
    Reading s t (reciprocal c) (reciprocal d) w v K := by
  intro a b hab hne
  have ho := ordered_of_cell hf hu hv hab (he _ _ hne) hne
  exact (h a b ho).restricted ho.toClassData hs ht hu hv w v

theorem uniform_bound (hf : Full c d) (hs : s ⊆ S) (ht : t ⊆ T)
    (hu : ∀ x ∈ s, IsUnit (x : ZMod q)) (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (hun : Uniform t (reciprocal d))
    (h : LocalEstimate S T c d K) (h' : LocalEstimate S T c (-d) K) (w v : ℤ → ℂ) :
    moment s t (reciprocal c) (reciprocal d) w v ≤
      (q.divisors.card : ℝ)^2 * K^2 * (mass s w * mass t v) := by
  have hp := primitive hf hu hv
  refine two_readings (reading_of_local hf hs ht hu hv (fun _ _ => shared hp hun) h w v) ?_
  rw [← neg_reciprocal]
  refine reading_of_local hf.neg hs ht hu hv ?_ h' w v
  intro a b he
  rw [neg_reciprocal] at he
  obtain ⟨e,he⟩ := he
  have ht' := cell_swap he
  rw [neg_neg] at ht'
  rw [Nat.gcd_comm]
  exact shared hp hun ⟨_,ht'⟩

def overhead (q : ℕ) : ℝ := (2^q.primeFactors.card * 2 : ℝ) * (q.divisors.card : ℝ)^2

/-- The colour split used to keep the common part of the depths small. -/
theorem colour_split (c d : ZMod q) (w v : ℤ → ℂ)
    (h : ∀ t' ⊆ t, Uniform t' (reciprocal d) →
      moment s t' (reciprocal c) (reciprocal d) w v ≤
        (q.divisors.card : ℝ)^2 * K^2 * (mass s w * mass t' v)) :
    moment s t (reciprocal c) (reciprocal d) w v ≤
      overhead q * K^2 * (mass s w * mass t v) := by
  let l (y : ℤ) := colour (reciprocal d y)
  have hl : ((t.image l).card : ℝ) ≤ 2^q.primeFactors.card * 2 := by
    exact_mod_cast colour_count (reciprocal d) t
  have hm := split_second (s := s) (t := t) l (reciprocal c) (reciprocal d) w v
    (K := (q.divisors.card : ℝ)^2 * K^2) fun b _ => by
      have hb : fibre t l b ⊆ t := filter_subset _ _
      rw [mul_assoc]
      exact h _ hb (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine hm.trans ?_
  unfold overhead
  have hw := mass_nonneg s w
  have hv' := mass_nonneg t v
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  ring

theorem profiles_to_tile (hf : Full c d) (hs : s ⊆ S) (ht : t ⊆ T)
    (hu : ∀ x ∈ s, IsUnit (x : ZMod q)) (hv : ∀ y ∈ t, IsUnit (y : ZMod q))
    (h : LocalEstimate S T c d K) (h' : LocalEstimate S T c (-d) K) (w v : ℤ → ℂ) :
    moment s t (reciprocal c) (reciprocal d) w v ≤
      overhead q * K^2 * (mass s w * mass t v) :=
  colour_split c d w v fun _ hb hun =>
    uniform_bound hf hs (hb.trans ht) hu (fun _ hy => hv _ (hb hy)) hun h h' w v

theorem overhead_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 0 < q → overhead q ≤ C * (q : ℝ)^ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hc⟩ := omega_subpower (show (1 : ℝ) ≤ 2 by norm_num) hδ
  obtain ⟨D,hD,hd⟩ := divisor_subpower hδ
  refine ⟨C*2*D^2, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by norm_num)) (one_le_pow₀ hD), fun q hq => ?_⟩
  have hp : 0 < (q : ℝ) := by positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hc _ hq) (by norm_num))
    (pow_le_pow_left₀ (Nat.cast_nonneg q.divisors.card) (hd q hq) 2)
    (sq_nonneg _) (by have := zero_lt_one.trans_le hC; positivity)).trans_eq ?_
  rw [show (q : ℝ)^ε = ((q : ℝ)^(ε/3))^3 by
    rw [← Real.rpow_mul_natCast hp.le, show ε/3 * (↑(3 : ℕ) : ℝ) = ε by norm_num]]
  ring

end BoxMoments.Pairing
