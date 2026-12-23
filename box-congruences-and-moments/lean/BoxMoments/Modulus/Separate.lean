module

public import BoxMoments.Modulus.Columns

/-!
# One vector separating all bounded integer rows from zero

Append the next coordinate as the units digit in a base larger than
every absolute entry. Reduction modulo the base detects that digit
even when the entries have either sign.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Modulus

variable {κ : Type*} [Fintype κ]

theorem digits (s : Finset κ) (D : ℕ) (hd : 0 < D) :
    ∃ z : Row κ, Small (D^s.card) z ∧ ∀ w : Row κ, (∀ i, (w i).natAbs < D) →
      w ⬝ᵥ z = 0 → ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by intro j; simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz,hw⟩ := ih
    let v : Row κ := Function.update z i 0
    have hem : ∀ j, v j = z j - (Pi.single i (z i) : Row κ) j := by
      intro j
      by_cases hj : j = i
      · simp [v,hj]
      simp [v,Function.update_of_ne hj,Pi.single_eq_of_ne hj]
    refine ⟨Pi.single i 1 + (D : ℤ) • v,?_,?_⟩
    · intro j
      rw [card_insert_of_notMem hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases hj : j = i
      · simpa [v,hj] using (Nat.one_le_pow _ _ hd : 1 ≤ D^(s.card+1))
      simp only [Pi.single_eq_of_ne hj,zero_add,v,Function.update_of_ne hj,
        Int.natAbs_mul,Int.natAbs_natCast,pow_succ']
      exact Nat.mul_le_mul_left _ (hz j)
    · intro w h h0
      rw [dotProduct_add,dotProduct_single,mul_one,dotProduct_smul,smul_eq_mul] at h0
      have hv : (D : ℤ) ∣ w i := ⟨-(w ⬝ᵥ v),by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h0⟩
      have hu : w i = 0 := by
        by_contra hn
        exact (h i).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hv))
      rw [hu,zero_add,show v = z - Pi.single i (z i) from funext hem,
        dotProduct_sub,dotProduct_single,hu,zero_mul,sub_zero] at h0
      have hh := hw w h ((mul_eq_zero.mp h0).resolve_left (by positivity))
      intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · exact hu
      exact hh j hm

theorem separate (B : ℕ) :
    ∃ z : Row κ, Small ((B+1) ^ Fintype.card κ) z ∧ ∀ w : Row κ, Small B w →
      w ⬝ᵥ z = 0 → w = 0 := by
  obtain ⟨z,hz,he⟩ := digits (univ : Finset κ) (B+1) (by positivity)
  exact ⟨z,by rwa [card_univ] at hz,fun w hw h => funext fun j =>
    he w (fun i => Nat.lt_succ_of_le (hw i)) h j (mem_univ _)⟩

end BoxMoments.Modulus
