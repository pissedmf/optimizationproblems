module

public import BoxMoments.Arithmetic.Retained
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Prefixes in the fixed order of the lists

The record increments are functions on the original index set. This
makes the order of conditioning independent of the prime and subset.
An ordered list of the positive increments connects the construction
to the integer estimate in Arithmetic.Retained.
-/

@[expose] public section

open Finset

namespace BoxMoments.Adelic

variable {ι : Type*} [LinearOrder ι]

def earlier (J : Finset ι) (i : ι) := J.filter (· < i)
def through (J : Finset ι) (i : ι) := J.filter (· ≤ i)
def later (J : Finset ι) (i : ι) := J.filter (i < ·)

theorem partition (J : Finset ι) (i : ι) : through J i ∪ later J i = J := by
  ext j
  simp only [through, later, mem_union, mem_filter]
  exact ⟨fun h => h.elim And.left And.left, fun h =>
    (le_or_gt j i).imp (And.intro h) (And.intro h)⟩

theorem disjoint (J : Finset ι) (i : ι) : Disjoint (through J i) (later J i) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge (mem_filter.mp hx).2) (mem_filter.mp hy).2

def level (b : ι → ℕ) (r : ℕ) (J : Finset ι) (i : ι) := max r ((earlier J i).sup b)
def step (b : ι → ℕ) (r : ℕ) (J : Finset ι) (i : ι) := b i - level b r J i

def records (b : ι → ℕ) (r : ℕ) (J : Finset ι) := J.filter (fun i => 0 < step b r J i)

def score (b : ι → ℕ) (r : ℕ) (J : Finset ι) (i : ι) :=
  (∑ j ∈ through J i, step b r J j) + step b r J i

def precision (b : ι → ℕ) (r : ℕ) (J : Finset ι) :=
  max r ((records b r J).sup (score b r J))

variable {b : ι → ℕ} {r : ℕ} {J : Finset ι} {i j : ι}

theorem level_le (bj : j ∈ J) (hj : j < i) : b j ≤ level b r J i :=
  (le_sup (f := b) (mem_filter.mpr ⟨bj, hj⟩)).trans (le_max_right _ _)

theorem records_strict (hi : i ∈ records b r J) (hj : j ∈ records b r J)
    (hl : i < j) : b i < b j :=
  (level_le (r := r) (b := b) (mem_filter.mp hi).1 hl).trans_lt (by
    have h := (mem_filter.mp hj).2
    unfold step at h
    omega)

/-- A downwards closed part of the scan. -/
def Initial (J T : Finset ι) : Prop :=
  T ⊆ J ∧ ∀ i ∈ T, ∀ j ∈ J, j < i → j ∈ T

theorem initial_self (J : Finset ι) : Initial J J :=
  ⟨Subset.rfl, fun _ _ _ hj _ => hj⟩

theorem initial_through (J : Finset ι) (i : ι) : Initial J (through J i) :=
  ⟨filter_subset _ _, fun _ hk _ hj h => mem_filter.mpr
    ⟨hj, (h.trans_le (mem_filter.mp hk).2).le⟩⟩

theorem initial_insert {s : Finset ι} (hlt : ∀ x ∈ s, x < i) (h : Initial J (insert i s)) :
    Initial J s ∧ earlier J i = s ∧ through J i = insert i s := by
  have hs : s ⊆ J := (subset_insert i s).trans h.1
  have hi : i ∈ J := h.1 (mem_insert_self _ _)
  have hsmall (j : ι) (hj : j ∈ J) (hl : j < i) : j ∈ s :=
    (mem_insert.mp (h.2 i (mem_insert_self _ _) j hj hl)).resolve_left hl.ne
  refine ⟨⟨hs, fun x hx j hj hl => hsmall j hj (hl.trans (hlt x hx))⟩, ?_, ?_⟩
  · exact Finset.ext fun j => mem_filter.trans
      ⟨fun h => hsmall j h.1 h.2, fun hj => ⟨hs hj, hlt j hj⟩⟩
  · ext j
    rw [through, mem_filter, mem_insert]
    refine ⟨fun h => h.2.eq_or_lt.imp_right (hsmall j h.1), ?_⟩
    rintro (rfl | hj)
    · exact ⟨hi, le_rfl⟩
    · exact ⟨hs hj, (hlt j hj).le⟩

theorem sum_steps {T : Finset ι} (h : Initial J T) (b : ι → ℕ) (r : ℕ) :
    r + ∑ i ∈ T, step b r J i = max r (T.sup b) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert i s hl ih =>
    obtain ⟨hs, he, _⟩ := initial_insert hl h
    have hi : i ∉ s := fun hi => (lt_irrefl _) (hl i hi)
    rw [sum_insert hi, add_comm (step _ _ _ _), ← add_assoc, ih hs, step, level, he, sup_insert,
      show b i ⊔ s.sup b = max (b i) (s.sup b) from rfl]
    omega

theorem sum_all (hr : r ≤ J.sup b) :
    r + ∑ i ∈ J, step b r J i = J.sup b :=
  (sum_steps (initial_self J) b r).trans (max_eq_right hr)

theorem sum_le (hr : r ≤ J.sup b) (i : ι) :
    ∑ j ∈ through J i, step b r J j ≤ J.sup b := by
  have he := sum_steps (initial_through J i) b r
  have hl : (through J i).sup b ≤ J.sup b := sup_mono (filter_subset _ _)
  omega

theorem peak_snoc (ds : List ℕ) (S d : ℕ) :
    Records.peak S (ds ++ [d]) = max (Records.peak S ds) (S + ds.sum + 2*d) := by
  induction ds generalizing S with
  | nil => simp [Records.peak]
  | cons x xs ih =>
    simp only [List.cons_append, Records.peak, ih, List.sum_cons, max_assoc, add_assoc]

/-- Read the positive increments in increasing order, keeping their partial sums. -/
theorem read_steps {T : Finset ι} (h : Initial J T) (b : ι → ℕ) (r : ℕ) :
    ∃ ds : List ℕ, ds.length = (T.filter (fun i => 0 < step b r J i)).card ∧
      ds.sum = ∑ i ∈ T, step b r J i ∧ Records.peak 0 ds ≤ precision b r J := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨[], by simp [Records.peak]⟩
  | insert i s hl ih =>
    obtain ⟨hs, _, he⟩ := initial_insert hl h
    have hi : i ∉ s := fun hi => (lt_irrefl _) (hl i hi)
    obtain ⟨ds, hlen, hsum, hpeak⟩ := ih hs
    by_cases hpos : 0 < step b r J i
    · refine ⟨ds ++ [step b r J i], ?_, ?_, ?_⟩
      · simp [filter_insert, hpos, hi, hlen]
      · simp [hsum, sum_insert hi, add_comm]
      · rw [peak_snoc, zero_add, max_le_iff]
        refine ⟨hpeak, ?_⟩
        have hrec : i ∈ records b r J := mem_filter.mpr ⟨h.1 (mem_insert_self _ _), hpos⟩
        have hh : score b r J i ≤ precision b r J :=
          (le_sup (f := score b r J) hrec).trans (le_max_right _ _)
        rw [score, he, sum_insert hi] at hh
        omega
    · exact ⟨ds, by simp [filter_insert, hpos, hlen],
        by simp [sum_insert hi, Nat.eq_zero_of_not_pos hpos, hsum], hpeak⟩

theorem threshold_le {k : ℕ} (hr : r ≤ J.sup b) (hk : (records b r J).card ≤ k) :
    Records.threshold k (J.sup b) ≤ precision b r J := by
  obtain ⟨ds, hlen, hsum, hpeak⟩ := read_steps (initial_self J) b r
  have ht := Records.retained (r := r) ds (hlen.le.trans hk)
  rw [hsum, sum_all hr] at ht
  exact ht.trans (max_le (le_max_left _ _) hpeak)

/-- Two equal maxima force at least one omission. -/
theorem card_records_tied (r : ℕ) (hi : i ∈ J) (hj : j ∈ J) (hn : i ≠ j) (h : b i = b j) :
    (records b r J).card < J.card := by
  refine card_lt_card ⟨filter_subset _ _, fun hs => ?_⟩
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact (records_strict (hs hi) (hs hj) hl).ne h
  · exact (records_strict (hs hj) (hs hi) hl).ne h.symm

theorem card_records_flat (r : ℕ) (h : ∀ i ∈ J, b i = 0 ∨ b i = J.sup b) :
    (records b r J).card ≤ 1 := by
  have hpos (i : ι) (hi : i ∈ records b r J) : b i = J.sup b := by
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact (h i hi).resolve_left (by unfold step at he; omega)
  refine card_le_one.mpr fun i hi j hj => ?_
  rcases lt_trichotomy i j with hl | he | hl
  · exact False.elim ((records_strict hi hj hl).ne ((hpos i hi).trans (hpos j hj).symm))
  · exact he
  · exact False.elim ((records_strict hj hi hl).ne ((hpos j hj).trans (hpos i hi).symm))

end BoxMoments.Adelic
