module

public import BoxMoments.Lines.Quadratic
public import BoxMoments.Projection.System

/-!
# One divisor class for all edges at once
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Lines

open Periods Projection

variable {m n : ℕ} {x y z : ℤ} {T : Finset ℤ}

theorem restrict (hd : m ∣ n) (he : cut n x = cut n y) : cut m x = cut m y := by
  have h₁ (u : ℤ) : m.gcd (cut n u) = cut m u := by
    rw [cut,← Nat.gcd_assoc,Nat.gcd_eq_left_iff_dvd.mpr hd]
    rfl
  rw [← h₁ x,← h₁ y,he]

theorem group (hn : 0 < n) (ht : T.Nonempty) (z : ℤ) :
    ∃ U ⊆ T, U.Nonempty ∧ T.card ≤ n.divisors.card*U.card ∧
      ∀ m, m ∣ n → ∀ x ∈ U, ∀ y ∈ U, cut m (x-z) = cut m (y-z) := by
  let f (x : ℤ) := cut n (x-z)
  let fibre (d : ℕ) := T.filter (fun x => f x = d)
  obtain ⟨d,hd,hmax⟩ := (T.image f).exists_max_image (fun d => (fibre d).card) (ht.image f)
  have hf : T.image f ⊆ n.divisors := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨cut_dvd _ _,hn.ne'⟩
  obtain ⟨x,hx,hxd⟩ := mem_image.mp hd
  refine ⟨fibre d,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,hxd⟩⟩,?_,?_⟩
  · calc
      T.card = ∑ k ∈ T.image f, (fibre k).card := card_eq_sum_card_image f T
      _ ≤ ∑ _ ∈ T.image f, (fibre d).card := sum_le_sum hmax
      _ = (T.image f).card*(fibre d).card := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hf)
  intro m hm u hu v hv
  exact restrict hm ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

end BoxMoments.Lines
