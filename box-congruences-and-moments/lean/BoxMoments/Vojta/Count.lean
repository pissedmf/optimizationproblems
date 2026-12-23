module

public import BoxMoments.Vojta.Prime

/-!
# Counting a rational prime once

The upstream counting model may omit a different finite set of primes.
Require the specializations at the other primes to be the actual reductions
in that model. The entire correction for omitted primes is explicit.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Finset
open scoped Classical

namespace BoxMoments.Vojta

def normLabel {F : Type} [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    Primes F ↪ ℕ := ⟨_, norm_injective h⟩

theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

/-- Restrict the global prime sum to a given finite list containing every
contact. The equality follows by an actual injection into rational primes. -/
theorem count_eq {X : Scheme.{0}} {π : X ⟶ sp ℚ} {F : Type} [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) (M : CountingModel π) (D : Set X) (x : Pt π F)
    (s : Finset ℕ) (hs : ∀ w, Hit M D x w → w.asIdeal.absNorm ∈ s) :
    count M D x =
      ∑ p ∈ s.filter (fun p => ∃ w, Hit M D x w ∧ w.asIdeal.absNorm = p), Real.log p := by
  let e := normLabel h
  let t := (s.preimage e e.injective.injOn).filter (Hit M D x)
  have ht (w : Primes F) : w ∈ t ↔ Hit M D x w := by
    simp only [t, mem_filter, mem_preimage]
    exact ⟨And.right, fun hw => ⟨hs w hw, hw⟩⟩
  have him : s.filter (fun p => ∃ w, Hit M D x w ∧ w.asIdeal.absNorm = p) = t.map e := by
    ext p
    rw [mem_filter, mem_map]
    constructor
    · rintro ⟨_, w, hw, he⟩
      exact ⟨w, (ht w).mpr hw, he⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hs w ((ht w).mp hw), w, (ht w).mp hw, rfl⟩
  unfold count
  rw [h, Nat.cast_one, div_one, him, sum_map]
  rw [finsum_eq_sum_of_support_subset _ (s := t)]
  · apply sum_congr rfl
    intro w hw
    rw [ite_eq_left ((ht w).mp hw)]
    rfl
  · intro w hw
    apply (ht w).mpr
    by_contra hn
    exact hw (ite_eq_right hn)

/-- A fixed finite exceptional set costs at most the sum of its logarithms. -/
theorem count_le {X : Scheme.{0}} {π : X ⟶ sp ℚ} {F : Type} [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) (M : CountingModel π) (D : Set X) (x : Pt π F)
    (s bad : Finset ℕ)
    (hs : ∀ w, Hit M D x w → w.asIdeal.absNorm ∉ bad → w.asIdeal.absNorm ∈ s) :
    count M D x ≤ (∑ p ∈ s, Real.log p) + ∑ p ∈ bad, Real.log p := by
  have hh (w : Primes F) (hw : Hit M D x w) : w.asIdeal.absNorm ∈ s ∪ bad := by
    by_cases hb : w.asIdeal.absNorm ∈ bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (hs w hw hb)
  rw [count_eq h M D x (s ∪ bad) hh, ← sum_union_inter]
  apply le_add_of_le_of_nonneg
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => log_nat_nonneg p)
  · exact sum_nonneg (fun p _ => log_nat_nonneg p)

end BoxMoments.Vojta
