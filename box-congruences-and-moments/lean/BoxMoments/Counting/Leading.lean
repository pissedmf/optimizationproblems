module

public import BoxMoments.Counting.Tiles
public import BoxMoments.Polynomial.Specialize

/-!
# Partial leading coefficient counting statements

The geometric estimate is kept as an explicit hypothesis. The definitions
quantify over arbitrary shifted boxes and coefficient arrays, with constants
independent of the modulus, polynomial, shift and lengths. Subsets of the
good sites are allowed in each statement.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*}

/-- Weighted product of lengths for a set of variables. -/
def budget (d : ι → ℕ) (L : ι → ℝ) (J : Finset ι) : ℝ := ∏ i ∈ J, L i ^ d i

@[simp] theorem budget_one (L : ι → ℝ) (J : Finset ι) :
    budget (fun _ => 1) L J = vol L J := by simp [budget, vol]

theorem budget_ge_one {L : ι → ℝ} (h : ∀ i, 1 ≤ L i) (d : ι → ℕ) (J : Finset ι) :
    1 ≤ budget d L J := one_le_prod₀ fun i _ => one_le_pow₀ (h i)

theorem budget_le {L U : ι → ℝ} (hl : ∀ i, 0 ≤ L i) (hu : ∀ i, L i ≤ U i)
    (d : ι → ℕ) (J : Finset ι) : budget d L J ≤ budget d U J :=
  prod_le_prod₀ (fun i _ => pow_nonneg (hl i) _) (fun i _ => pow_le_pow_left₀ (hl i) (hu i) _)

theorem budget_side {L : ι → ℝ} {d : ι → ℕ} (hl : ∀ i, 1 ≤ L i)
    (hd : ∀ i, 0 < d i) {J : Finset ι} {i : ι} (hi : i ∈ J) : L i ≤ budget d L J := by
  have h := pow_le_pow_right₀ (hl i) (show 1 ≤ d i from hd i)
  rw [pow_one] at h
  refine h.trans ?_
  have h' : (∏ j ∈ ({i} : Finset ι), L j ^ d j) ≤ budget d L J :=
    prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hi)
      (fun j _ => pow_nonneg (zero_le_one.trans (hl j)) _) (fun j _ _ => one_le_pow₀ (hl j))
  simpa only [prod_singleton] using h'

variable [DecidableEq ι]

theorem budget_power {L : ι → ℝ} (hl : ∀ i, 0 ≤ L i) (d : ι → ℕ)
    (J : Finset ι) (t : ℝ) : budget d (fun i => L i ^ t) J = (budget d L J)^t := by
  rw [budget, budget, ← prod_rpow _ _ (fun i => pow_nonneg (hl i) _)]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul_natCast (hl i), ← Real.rpow_natCast_mul (hl i), mul_comm t]

theorem budget_keep (d : ι → ℕ) (L : ι → ℝ) (A : Finset ι) (J : Finset A) :
    budget (keep A d) (keep A L) J = budget d L (expand A J) := by
  rw [budget, budget, expand, prod_image Subtype.val_injective.injOn]
  rfl

variable [Fintype ι] {q : ℕ}

/-- The partial top coefficient evaluated on the integer tuple. -/
def atSite (d : ι → ℕ) (c : Coeff ι (ZMod q)) (J : Finset ι) (x : ι → ℤ) :=
  Grid.top d c J (fun i => (x i : ZMod q))

namespace Leading

/-- Good site at real lengths L with a fixed comparison loss C. -/
def Good (d : ι → ℕ) (c : Coeff ι (ZMod q)) (L : ι → ℝ) (C : ℝ) (x : ι → ℤ) : Prop :=
  atSite d c ∅ x = 0 ∧ ∀ J : Finset ι, J.Nonempty →
    budget d L J ≤ C * (addOrderOf (atSite d c J x) : ℝ)

/-- Strict gain, expressed as a multiplier on the budget side. -/
def Strong (d : ι → ℕ) (c : Coeff ι (ZMod q)) (H : ι → ℕ) (γ : ℝ) (x : ι → ℤ) : Prop :=
  atSite d c ∅ x = 0 ∧ ∀ J : Finset ι, J.Nonempty →
    volume H ^ γ * budget d (sides H) J ≤ (addOrderOf (atSite d c J x) : ℝ)

/-- Section 5, strict version of the partial coefficient estimate. -/
structure Strict (d : ι → ℕ) (α γ K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ (q : ℕ), 1 < q → ∀ (c : Coeff ι (ZMod q)) (a : ι → ℤ) (H : ι → ℕ),
    (∀ i, 0 < H i) → ∀ E ⊆ sites a H, (∀ x ∈ E, Strong d c H γ x) →
    (E.card : ℝ) ≤ K * volume H ^ α

/-- The conclusion of Theorem 1.3, with a displayed implicit constant. -/
structure Short (d : ι → ℕ) (C ε K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ (q : ℕ), 1 < q → ∀ (c : Coeff ι (ZMod q)) (a : ι → ℤ) (H : ι → ℕ),
    (∀ i, 0 < H i) → ∀ E ⊆ sites a H, (∀ x ∈ E, Good d c (sides H) C x) →
    (E.card : ℝ) ≤ K * volume H ^ ε

/-- The real-length variant (5.8). -/
structure Tiled (d : ι → ℕ) (C ε K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ (q : ℕ), 1 < q → ∀ (c : Coeff ι (ZMod q)) (a : ι → ℤ) (H : ι → ℕ)
    (L : ι → ℝ), (∀ i, 1 ≤ L i) → (∀ i, L i ≤ sides H i) →
    ∀ E ⊆ sites a H, (∀ x ∈ E, Good d c L C x) →
    (E.card : ℝ) ≤ K * volume H ^ ε * ∏ i, sides H i / L i

variable {d : ι → ℕ} {C K ε : ℝ}

theorem Good.smaller {c : Coeff ι (ZMod q)} {L U : ι → ℝ} {x : ι → ℤ}
    (h : Good d c U C x) (hl : ∀ i, 0 ≤ L i) (hu : ∀ i, L i ≤ U i) : Good d c L C x :=
  ⟨h.1, fun J hJ => (budget_le hl hu d J).trans (h.2 J hJ)⟩

theorem Short.tiled (h : Short d C ε K) (hε : 0 ≤ ε) :
    Tiled d C ε (3 ^ Fintype.card ι * K) := by
  have hk := h.nonneg
  refine ⟨by positivity, ?_⟩
  intro q hq c a H L hl hh E he hg
  have hm : 0 ≤ volume H := volume_nonneg H
  have ht : (E.card : ℝ) ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / L i) * (K * volume H ^ ε) := by
    refine Tiles.transfer he hl hh (by positivity) ?_
    intro a' S hse hs
    have hp := Tiles.width_pos hl
    refine (h.bound q hq c a' _ hp S hs ?_).trans ?_
    · exact fun x hx => (hg x (hse hx)).smaller (fun _ => Nat.cast_nonneg _) (Tiles.width_le hl)
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (volume_nonneg _)
        (volume_mono (Tiles.width_le_nat hl hh)) hε) hk
  exact ht.trans_eq (by ring)

end Leading

end BoxMoments
