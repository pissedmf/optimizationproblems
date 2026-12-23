module

public import BoxMoments.TriangleMoment.Supply
public import BoxMoments.TriangleMoment.Small

/-!
# Cubes and fourth powers with an arbitrary strict exponent
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {γ ε C : ℝ}

def Strict (γ ε C : ℝ) :=
  ∀ (q : ℕ) [NeZero q] (c : Index → ZMod q) (N : Powers) (D : Layout)
    (H : Index → ℕ) (z : Index → ℤ) (s : Index → Finset ℤ),
    N.Orders D (indices c) → q = N.Q → Band N → (∀ i, 0 < H i) →
    (∀ J, size H J ≤ modulus c J) → Margin H γ q →
    (∀ i, s i ⊆ units q (z i) (H i)) →
    ∀ w : Index → ℤ → ℂ, mixed s (fun i => reciprocal (c i)) w ≤
      C * (q:ℝ)^ε * weightMass s w

theorem strict (hi : ∀ d, IntegralSupply d) (ht : Pairing.TwoLists)
    (hr : Leading.StrictRanges (fun _ : Index => 1))
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < ε) : ∃ C, 1 ≤ C ∧ Strict γ ε C := by
  obtain ⟨A,ha,hp⟩ := pairs_at ht (half_pos he)
  obtain ⟨L,_,hb⟩ := energy_bound (show (1:ℝ) ≤ 2 by norm_num) hr (half_pos he)
  have hc : A ≤ constant A L := le_max_of_le_right (by nlinarith)
  have hc' := constant_one ha L
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (supply hi hp ha hc (half_pos he) hg hg')
  obtain ⟨B,hB,hb'⟩ := price_subpower (half_pos he)
  let C := max (Q:ℝ) (2*B*constant A L)
  have hC : 2*B*constant A L ≤ C := le_max_right _ _
  refine ⟨C,(one_le_mul_of_one_le_of_one_le (by linarith) hc').trans hC,?_⟩
  intro q inst c N D H z s hm hq hd hh hw hv hs w
  have hn := NeZero.pos q
  have hq' : 1 < q := N.hp.one_lt.trans_le (Nat.le_of_dvd hn
    (Nat.dvd_of_mem_primeFactors (hm.edge hq).member))
  by_cases hlq : q < Q
  · rw [mixed_profile]
    refine (mass_le_cross (box s) (part c univ) (tensor w)).trans ?_
    exact minor hs (Subset.refl _) hg he hv ((Nat.cast_le.mpr hlq.le).trans (le_max_left _ _)) w
  obtain ⟨G,k,K,h₀,h₁,h₂,hK⟩ := hQ q (le_of_not_gt hlq) H hh hv
  have hl : constant A L * volume H ^ (ε/2) ≤ K^2 := by
    rw [hK]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (volume_nonneg _) (hv.volume_le hn hg) (half_pos he).le)
      (zero_le_one.trans hc')
  refine (EdgeWidths.strict hm hq hd h₀ h₁ h₂ hs hw hb hq' (half_pos he).le ha hp hl w).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (weightMass_nonneg _ _)
  have hj := hb' q q hn (Nat.le_self_pow (by decide) q)
  calc
    _ ≤ 2 * (B * (q:ℝ)^(ε/2)) * K^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (sq_nonneg _)
    _ = 2 * B * constant A L * (q:ℝ)^ε := by
      have hu := Real.rpow_add (Nat.cast_pos (α := ℝ) |>.mpr hn) (ε/2) (ε/2)
      rw [add_halves] at hu
      rw [hK,hu]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end BoxMoments.TriangleMoment
