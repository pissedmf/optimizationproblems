module

public import BoxMoments.Triples.Recombine

/-!
# The joint-conductor bound on short boxes
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {ε : ℝ}

theorem price_subpower (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q M : ℕ, 0 < q → q ≤ M^2 → priceFactor q ≤ C * (M : ℝ)^ε := by
  let η := ε / 38
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨A,hA,ha⟩ := omega_subpower (show (1:ℝ) ≤ 2 by norm_num) hη
  obtain ⟨B,hB,hb⟩ := Pairing.divisor_subpower hη
  refine ⟨A^3 * 4 * B^16,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (by norm_num)) (one_le_pow₀ hB),?_⟩
  intro q M hq hm
  have hq' := Nat.cast_nonneg (α := ℝ) q
  have hc : 0 ≤ A^3 * 4 * B^16 := by have := zero_le_one.trans hA; positivity
  have hmax : ((q:ℝ)^η)^19 ≤ (M:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast hq']
    have hh := Real.rpow_le_rpow hq' (Nat.cast_le.mpr hm)
      (mul_nonneg hη.le (Nat.cast_nonneg 19))
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show (↑(2:ℕ):ℝ) * (η * (↑(19:ℕ):ℝ)) = ε by unfold η; norm_num; ring] at hh
    exact hh
  unfold priceFactor
  calc
    _ ≤ (A * (q:ℝ)^η)^3 * 4 * (B * (q:ℝ)^η)^16 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (ha q hq) 3)
        (by norm_num)) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb q hq) 16) (by positivity)
          (by have := zero_le_one.trans hA; positivity)
    _ = A^3 * 4 * B^16 * ((q:ℝ)^η)^19 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax hc

def ShortAt (ε A : ℝ) (q : ℕ) [NeZero q] (c : Index → ZMod q) (H : Index → ℕ) :=
  ∀ u : Index → ℤ, ∀ s : Index → Finset ℤ, (∀ i, s i ⊆ units q (u i) (H i)) →
    ∀ w : Index → ℤ → ℂ, mixed s (fun i => reciprocal (c i)) w ≤
      A * volume H ^ ε * weightMass s w

def JointAt (ε A : ℝ) := ∀ (q : ℕ) [NeZero q], ∀ (c : Index → ZMod q) (H : Index → ℕ),
    modulus c univ = q → (∀ i, 0 < H i) → (∀ J, size H J ≤ modulus c J) →
    volume H * loss (indices c) ≤ q → ShortAt ε A q c H

theorem joint_at (input : Leading.StrictRanges (fun _ : Index => 1)) (pairs : Pairing.TwoLists)
    (he : 0 < ε) : ∃ A, 1 ≤ A ∧ JointAt ε A := by
  obtain ⟨A,hA,hp⟩ := pairs_at pairs (half_pos he)
  obtain ⟨K,_,hb⟩ := energy_bound (show (1:ℝ) ≤ 2 by norm_num) input (half_pos he)
  obtain ⟨C,hC,hc⟩ := price_subpower (half_pos he)
  refine ⟨C * constant A K,one_le_mul_of_one_le_of_one_le hC (constant_one hA K),?_⟩
  intro q inst c H hf hh h hM u s hs w
  have hv := zero_lt_one.trans_le (volume_ge_one hh)
  have ht : C * constant A K * volume H ^ ε =
      C * volume H ^ (ε/2) * (constant A K * volume H ^ (ε/2)) := by
    rw [← mul_mul_mul_comm,← Real.rpow_add hv,add_halves]
  rw [ht]
  have hm : 0 ≤ constant A K * volume H ^ (ε/2) :=
    mul_nonneg (zero_le_one.trans (constant_one hA K)) (by positivity)
  by_cases hl : size H univ ^ 2 ≤ modulus c univ
  · have hcost := one_le_mul_of_one_le_of_one_le hC
      (Real.one_le_rpow (volume_ge_one hh) (half_pos he).le)
    have hbase : mixed s (fun i => reciprocal (c i)) w ≤
        constant A K * volume H ^ (ε/2) * weightMass s w := by
      by_cases hq : 1 < q
      · rw [mixed_profile]
        have hb' : EnergyBound 3 (↑(2:ℕ)) (ε/2) K := by simpa
        change profileMass (box s) c w ≤ _
        simpa only [constant,Nat.cast_ofNat] using
          large_joint hb' (by decide) hq hh hs h hl (half_pos he).le hA hp w
      · refine (mixed_of_fibres s _ w (B := 1) ?_).trans (mul_le_mul_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le (constant_one hA K)
            (Real.one_le_rpow (volume_ge_one hh) (half_pos he).le)) (weightMass_nonneg _ _))
        intro t
        apply Nat.cast_le_one.mpr
        refine (card_le_card ((filter_subset _ _).trans (show box s ⊆ sites u H from ?_))).trans ?_
        · exact fun _ hx => mem_box.mpr fun i => (mem_units.mp (hs i (mem_box.mp hx i))).1
        · rw [sites,card_box]
          simp_rw [card_interval]
          exact (h univ).trans (hf.le.trans (le_of_not_gt hq))
    exact hbase.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm hcost)
      (weightMass_nonneg _ _))
  · have hgt := lt_of_not_ge hl
    rw [hf] at hgt
    have h1 : 1 < q := by
      by_contra! hn
      have hm' := (h univ).trans hf.le
      exact hgt.not_ge ((pow_le_of_le_one (Nat.zero_le _) (hm'.trans hn) (by decide : (2:ℕ) ≠ 0)).trans hm')
    have ht' := hc q _ (NeZero.pos q) hgt.le
    rw [size_cast] at ht'
    exact (small_joint hb h1 hf hh hs h hM (half_pos he).le hA hp w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hm) (weightMass_nonneg _ _))

end BoxMoments.Triples
