module

public import BoxMoments.Triples.Design

/-!
# Large conductors without order stratification

Keep every singleton exponent. The other subsets are guaranteed
at least half their original exponents, rounded up at each prime.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {u : Index → ℤ} {H : Index → ℕ} {ε K C : ℝ}

def demand (b : Index → ℕ) (J : Finset Index) :=
  if J.card ≤ 1 then J.sup b else (J.sup b + 1)/2

theorem demand_le (b : Index → ℕ) (J : Finset Index) : demand b J ≤ J.sup b := by
  unfold demand
  split <;> omega

theorem demand_half (b : Index → ℕ) (J : Finset Index) : J.sup b ≤ demand b J * 2 := by
  unfold demand
  split <;> omega

def modulus (c : Index → ZMod q) (J : Finset Index) :=
  J.lcm fun i => addOrderOf (c i)

omit [NeZero q] in
theorem demand_available (p : ℕ)
    (J : Finset Index) {x : Point} (hu : ∀ i, IsUnit (x i : ZMod q)) :
    demand (levels c p) J ≤ budget J (levels c p) (exponent p (part c J x)) := by
  unfold demand
  split_ifs with hm
  · rcases (Nat.eq_zero_or_pos J.card) with h|h
    · rw [card_eq_zero.mp h,sup_empty]; exact Nat.zero_le _
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hm h)
    have he : exponent p (part c {i} x) = ({i} : Finset Index).sup (levels c p) := by
      rw [sup_singleton,part,sum_singleton,exponent,reciprocal_order _ (hu i)]
      rfl
    rw [he,budget_self]
  · have h := budget_half J (levels c p) (exponent p (part c J x))
    omega

theorem demand_capacity (h : ∀ J, size H J ≤ modulus c J)
    (hlarge : ∀ J : Finset Index, 2 ≤ J.card → size H J ^ 2 ≤ modulus c J) (J : Finset Index) :
    size H J ≤ ∏ p ∈ q.primeFactors, p^demand (levels c p) J := by
  by_cases hcard : J.card ≤ 1
  · simpa only [demand,ite_eq_left hcard,joint_assembled,modulus] using h J
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  refine (hlarge J (by omega)).trans ?_
  rw [modulus,← joint_assembled,← prod_pow]
  exact prod_le_prod fun p hp => by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (demand_half _ _)

theorem large_bound (hb : EnergyBound 3 C ε K) (hC : 1 ≤ C) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (h : ∀ J, size H J ≤ modulus c J)
    (hlarge : ∀ J : Finset Index, 2 ≤ J.card → size H J ^ 2 ≤ modulus c J)
    (w : Index → ℤ → ℂ) : profileMass (box s) c w ≤ K * volume H ^ ε * weightMass s w := by
  refine design_bound hb hC hq hh hs (Subset.refl _) (fun p J => demand (levels c p) J)
    (fun _ _ _ => demand_half _ _) (fun _ _ _ => demand_le _ _) ?_
    (fun p _ J x hx => demand_available p J (on_units hs x hx)) w
  intro J
  rw [← size_cast]
  exact (Nat.cast_le.mpr (demand_capacity h hlarge J)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)

end BoxMoments.Triples
