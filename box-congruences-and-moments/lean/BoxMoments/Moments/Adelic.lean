module

public import BoxMoments.Adelic.Alignment
public import BoxMoments.Moments.PrimePower

/-!
# Arbitrary conductor profiles

Theorem 8.1, including minimization over all admissible forests and its
sharp corollaries. The only counting hypothesis is the short, strict
partial-leading-coefficient estimate for multiaffine restrictions.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n q : ℕ} {F : Finset ℕ} {c : Fin n → ZMod q} {ε K : ℝ}

/-- A bound uniform over all admissible sets of at most n primes. -/
def pieceCost (n : ℕ) : ℝ := ((Fintype.card (Orientation.Record (Fin n)) : ℝ)^n)^n

theorem pieces_le [NeZero n] (h : Admissible F c) (s : Fin n → Finset ℤ)
    (l : Fin n → ℤ → (↥F → Orientation.Record (Fin n))) :
    ((box (labels s l)).card : ℝ) ≤ pieceCost n := by
  have he := label_count s l
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at he
  rw [card_box, pieceCost]
  have ht := he.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right Fintype.card_pos h.card_lt.le) n)
  exact_mod_cast ht

theorem at_forest [NeZero q] [NeZero n] (hb : EnergyBound n (orientationCost n) ε K)
    (hk : 0 ≤ K) (hq : 1 < q) (h : Admissible F c)
    {s : Fin n → Finset ℤ} {u : Fin n → ℤ} {H : Fin n → ℕ}
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i)) (w : Fin n → ℤ → ℂ) :
    Bound F s H c w ε (pieceCost n * K) := by
  obtain ⟨l, hl⟩ := align h hs
  let B := K * volume H ^ ε * scale (sides H) (retained F c)
  have hpiece (v : Fin n → ↥F → Orientation.Record (Fin n)) (hv : v ∈ box (labels s l)) :
      mixed (piece s l v) (fun i => reciprocal (c i)) w ≤ B * weightMass (piece s l v) w := by
    obtain ⟨σ, hσ⟩ := hl v hv
    have ht := aligned_bound hb hq (fun i => (piece_subset s l v i).trans (hs i)) hh
      (fun _ _ => orientationLoss_one _) (orientationLoss_bound _) hσ (orientWeight σ w)
    rw [Bound, signed_phase, mixed_orient, signed_retained, weightMass_orient] at ht
    exact ht
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hk (Real.rpow_nonneg (volume_nonneg _) _))
    (scale_pos _ _).le
  unfold Bound
  refine (mixed_combine s _ w l hpiece).trans ?_
  rw [mul_assoc (pieceCost n) K, mul_assoc (pieceCost n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pieces_le h s l) hB)
    (weightMass_nonneg s w)

/-- Uniformity in F is explicit. -/
theorem forest_bound [NeZero n] (input : Leading.StrictRanges (fun _ : Fin n => 1))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      ∀ F, Admissible F c → Bound F s H c w ε K := by
  obtain ⟨K, hk, hb⟩ := energy_bound (orientationCost_one (n := n)) input he
  exact ⟨pieceCost n * K, mul_nonneg (by unfold pieceCost; positivity) hk, fun _ _ hq _ _ _ _ w hh hs _ h =>
    at_forest hb hk hq h hh hs w⟩

open Classical in
def forests (c : Fin n → ZMod q) :=
  q.primeFactors.powerset.filter (fun F => Admissible F c)

@[simp] theorem mem_forests : F ∈ forests c ↔ Admissible F c := by
  classical
  rw [forests, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩

theorem forests_nonempty (c : Fin n → ZMod q) : (forests c).Nonempty :=
  ⟨∅, mem_forests.mpr (admissible_empty c)⟩

def bestScale (H : Fin n → ℕ) (c : Fin n → ZMod q) :=
  (forests c).inf' (forests_nonempty c) (fun F => scale (sides H) (retained F c))

/-- Theorem 8.1 with the finite minimum in the estimate itself. -/
theorem arbitrary_conductors [NeZero n] (input : Leading.StrictRanges (fun _ : Fin n => 1))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      mixed s (fun i => reciprocal (c i)) w ≤
        K * volume H ^ ε * bestScale H c * weightMass s w := by
  obtain ⟨K, hk, hb⟩ := forest_bound input he
  refine ⟨K, hk, ?_⟩
  intro q inst hq c u H s w hh hs
  obtain ⟨F, hf, heq⟩ := exists_mem_eq_inf' (forests_nonempty c)
    (fun F => scale (sides H) (retained F c))
  rw [bestScale, heq]
  exact hb q hq c u H s w hh hs F (mem_forests.mp hf)

open Classical in
def essential (c : Fin n → ZMod q) :=
  q.primeFactors.filter (fun p => ∃ t, TiedHigh (levels c p) t)

def OnForest (c : Fin n → ZMod q) : Prop :=
  (Forest.graph (high (essential c) c)).IsAcyclic

theorem essential_full (c : Fin n → ZMod q) : Full (essential c) c := by
  classical
  exact fun p hp t ht => mem_filter.mpr ⟨hp, t, ht⟩

theorem essential_admissible (h : OnForest c) : Admissible (essential c) c := by
  classical
  exact ⟨filter_subset _ _, fun _ hp => (mem_filter.mp hp).2, h⟩

/-- A cube-free modulus times a coprime prime power has at most one
prime with exponent at least three. This condition suffices for all lists. -/
theorem one_deep [NeZero q] (c : Fin n → ZMod q) {P : ℕ}
    (h : ∀ p : ℕ, p.Prime → p^3 ∣ q → p = P) : OnForest c := by
  classical
  have hp (p : ↥(essential c)) : p.val = P := by
    obtain ⟨hp, t, ht, i, _, _, hi, _⟩ := mem_filter.mp p.property
    have h3 : 3 ≤ q.factorization p.val := ht.trans (hi.ge.trans (levels_le c _ i))
    exact h p.val (Nat.prime_of_mem_primeFactors hp)
      ((pow_dvd_pow _ h3).trans (Nat.ordProj_dvd _ _))
  have : Subsingleton ↥(essential c) := ⟨fun i j => Subtype.ext ((hp i).trans (hp j).symm)⟩
  exact Forest.one_left _

theorem sharp_on_forest [NeZero n] (input : Leading.StrictRanges (fun _ : Fin n => 1))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      OnForest c → Sharp s H c w ε K := by
  obtain ⟨K, hk, hb⟩ := forest_bound input he
  refine ⟨K, hk, ?_⟩
  intro q inst hq c u H s w hh hs h
  have ht := hb q hq c u H s w hh hs _ (essential_admissible h)
  rw [Bound, full_retained (essential_full c)] at ht
  exact ht

theorem sharp_one_deep [NeZero n] (input : Leading.StrictRanges (fun _ : Fin n => 1))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      (∃ P : ℕ, ∀ p : ℕ, p.Prime → p^3 ∣ q → p = P) →
      ∀ (c : Fin n → ZMod q) (u : Fin n → ℤ) (H : Fin n → ℕ) (s : Fin n → Finset ℤ)
      (w : Fin n → ℤ → ℂ), (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
      Sharp s H c w ε K := by
  obtain ⟨K, hk, hb⟩ := sharp_on_forest input he
  refine ⟨K, hk, ?_⟩
  rintro q inst hq ⟨P,hp⟩ c u H s w hh hs
  exact hb q hq c u H s w hh hs (one_deep c hp)

end BoxMoments.Adelic
