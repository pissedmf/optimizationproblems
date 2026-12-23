module

public import ModularHyperbolas.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partition at a weighted volume cap

Section 11 uses a greedy cut. Here we bisect any side of length at least two,
rounding to integers. Each child gets at least a third of the length. The
weighted volume decreases by at least the same proportion as the length,
because the coordinate degree is positive. These two facts give a uniform
factor of three in any dimension.
-/

@[expose] public section

namespace ModularHyperbolas

open Finset Function

variable {n : ℕ}

/-- Charge subintervals linearly in their length, using the original length
for all but one of the factors from coordinate `j`. -/
private theorem linear_charge (d H : Fin n → ℕ) (j : Fin n) (hd : 0 < d j) :
    ∃ z : ℕ, weightedVolume d H = H j * z ∧
      ∀ k ≤ H j, weightedVolume d (update H j k) ≤ k * z := by
  let R := ∏ i ∈ univ.erase j, H i ^ d i
  refine ⟨H j ^ (d j - 1) * R, ?_, ?_⟩
  · unfold weightedVolume
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hd]
  · intro k hk
    have hR : (∏ i ∈ univ.erase j, update H j k i ^ d i) = R := by
      refine prod_congr rfl fun i hi => ?_
      rw [update_of_ne (mem_erase.mp hi).1]
    unfold weightedVolume
    rw [← mul_prod_erase _ _ (mem_univ j), hR, update_self, ← mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      k ^ d j = k * k ^ (d j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      _ ≤ k * H j ^ (d j - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)

private theorem partition_mul {d H : Fin n → ℕ} {a : Fin n → ℤ}
    {S : Finset (Fin n → ℤ)} {B C : ℝ}
    (hd : ∀ i, 0 < d i) (hH : ∀ i, 0 < H i)
    (hS : (↑S : Set _) ⊆ box a H) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hbig : B < (weightedVolume d H : ℝ))
    (hsmall : ∀ (b : Fin n → ℤ) (K : Fin n → ℕ) (T : Finset (Fin n → ℤ)),
      (∀ i, 0 < K i) → (∀ i, K i ≤ H i) → (↑T : Set _) ⊆ box b K → T ⊆ S →
      (weightedVolume d K : ℝ) ≤ B → (T.card : ℝ) ≤ C) :
    (S.card : ℝ) * B ≤ 3 * (weightedVolume d H : ℝ) * C := by
  generalize hm : ∑ i, H i = m
  induction m using Nat.strong_induction_on generalizing H a S with
  | ind m ih =>
    obtain ⟨j, hj⟩ : ∃ j, 2 ≤ H j := by
      by_contra! h
      have h1 : ∀ i, H i = 1 := fun i => by
        have := hH i
        have := h i
        omega
      simp [weightedVolume, h1] at hbig
      exact (not_lt.mpr hB) hbig
    obtain ⟨z, hz, hcharge⟩ := linear_charge d H j (hd j)
    have child (k : ℕ) (hk : 0 < k) (hk' : k < H j) (hk3 : H j ≤ 3 * k)
        (b : Fin n → ℤ) (T : Finset (Fin n → ℤ))
        (hT : (↑T : Set _) ⊆ box b (update H j k)) (hTS : T ⊆ S) :
        (T.card : ℝ) * B ≤ 3 * (↑(k * z) : ℝ) * C := by
      have hK : ∀ i, 0 < update H j k i := by
        intro i
        by_cases hij : i = j
        · simpa [hij] using hk
        · simpa [hij] using hH i
      have hKH : ∀ i, update H j k i ≤ H i := by
        intro i
        by_cases hij : i = j
        · simpa [hij] using hk'.le
        · simp [hij]
      by_cases hcap : (weightedVolume d (update H j k) : ℝ) ≤ B
      · have hcost : B ≤ 3 * (↑(k * z) : ℝ) := by
          refine hbig.le.trans ?_
          rw [hz]
          exact_mod_cast (show H j * z ≤ 3 * (k * z) by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right z hk3)
        calc
          (T.card : ℝ) * B ≤ C * B :=
            mul_le_mul_of_nonneg_right (hsmall b _ T hK hKH hT hTS hcap)
              (zero_le_one.trans hB)
          _ ≤ C * (3 * (↑(k * z) : ℝ)) := mul_le_mul_of_nonneg_left hcost hC
          _ = _ := mul_comm _ _
      · have hlt : ∑ i, update H j k i < m := by
          rw [← hm]
          exact sum_lt_sum (fun i _ => hKH i) ⟨j, mem_univ j, by simpa using hk'⟩
        have hsub : (T.card : ℝ) * B ≤ 3 * (weightedVolume d (update H j k) : ℝ) * C := by
          apply ih _ hlt hK hT (lt_of_not_ge hcap) _ rfl
          intro b' K' T' hK' hK'K hT' hT'T
          exact hsmall b' K' T' hK' (fun i => (hK'K i).trans (hKH i)) hT' (hT'T.trans hTS)
        exact hsub.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcharge k hk'.le))
            (by norm_num)) hC)
    let l := H j / 2
    let r := H j - l
    have hl : 0 < l ∧ l < H j ∧ H j ≤ 3 * l := by
      dsimp [l]
      omega
    have hr : 0 < r ∧ r < H j ∧ H j ≤ 3 * r := by
      dsimp [r, l]
      omega
    have hlr : l + r = H j := by omega
    let P := fun x : Fin n → ℤ => x j ≤ a j + (l : ℤ)
    let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (x j ≤ a j + (l : ℤ)))
    have hleft : (↑(S.filter P) : Set _) ⊆ box a (update H j l) := by
      intro x hx i
      obtain ⟨hxS, hxP⟩ := mem_filter.mp hx
      by_cases hij : i = j
      · subst i
        exact ⟨(hS hxS j).1, by simpa [P] using hxP⟩
      · simpa [hij] using hS hxS i
    have hright : (↑(S.filter fun x => ¬ P x) : Set _) ⊆
        box (update a j (a j + (l : ℤ))) (update H j r) := by
      intro x hx i
      obtain ⟨hxS, hxP⟩ := mem_filter.mp hx
      by_cases hij : i = j
      · subst i
        simp only [update_self]
        have := (hS hxS j).2
        unfold P at hxP
        omega
      · simpa [hij] using hS hxS i
    have hL := child l hl.1 hl.2.1 hl.2.2 _ _ hleft (filter_subset _ _)
    have hR := child r hr.1 hr.2.1 hr.2.2 _ _ hright (filter_subset _ _)
    have hLR := add_le_add hL hR
    rw [← add_mul, ← Nat.cast_add, card_filter_add_card_filter_not, ← add_mul,
      ← mul_add, ← Nat.cast_add, ← add_mul, hlr, ← hz] at hLR
    exact hLR

/-- Uniform endpoint covering estimate. A bound `C` on the number of sites in
all translated subboxes of weighted volume at most `B` yields the stated bound
on the entire box when its weighted volume exceeds `B`. -/
theorem partition_bound {d H : Fin n → ℕ} {a : Fin n → ℤ}
    {S : Finset (Fin n → ℤ)} {B C : ℝ}
    (hd : ∀ i, 0 < d i) (hH : ∀ i, 0 < H i)
    (hS : (↑S : Set _) ⊆ box a H) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hbig : B < (weightedVolume d H : ℝ))
    (hsmall : ∀ (b : Fin n → ℤ) (K : Fin n → ℕ) (T : Finset (Fin n → ℤ)),
      (∀ i, 0 < K i) → (∀ i, K i ≤ H i) → (↑T : Set _) ⊆ box b K → T ⊆ S →
      (weightedVolume d K : ℝ) ≤ B → (T.card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ 3 * ((weightedVolume d H : ℝ) / B) * C := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (zero_lt_one.trans_le hB)]
  exact partition_mul hd hH hS hB hC hbig hsmall

end ModularHyperbolas
