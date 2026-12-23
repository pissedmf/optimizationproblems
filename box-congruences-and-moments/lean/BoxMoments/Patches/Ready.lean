module

public import BoxMoments.Patches.Widths

/-!
# Uniform patch extraction with an integer margin

If the product of the two widths times G is bounded by the
modulus, and the modulus is at most a fixed power of G, then
the exponent of the retained set can be fixed in advance.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Patch

variable {G k d D N H K : ℕ} {α β : ℝ}

def Ready (G k d D : ℕ) (α β : ℝ) :=
  ∀ {N H K : ℕ} {E : SiteSet} {T : TestList}, N ≤ G^k →
    0 < H → 0 < K → H*K*G ≤ N → Spread E Prod.fst H → Spread E Prod.snd K →
    Batch N d E T → (G:ℝ)^α ≤ E.card →
    ∃ W : PlanarPiece E T D, (G:ℝ)^β ≤ W.nodes.card

theorem upper_power (hk : 0 < k) (hn : N ≤ G^k) (ha : 0 < α) :
    (N:ℝ)^(α/k) ≤ (G:ℝ)^α := by
  have hc : (N:ℝ) ≤ (G:ℝ)^k := by exact_mod_cast hn
  have ht := Real.rpow_le_rpow (Nat.cast_nonneg _) hc (div_pos ha (Nat.cast_pos.mpr hk)).le
  rwa [← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity)] at ht

theorem power_area (hk : 0 < k) (hn : N ≤ G^k) (hp : 0 < N)
    (hv : H*K*G ≤ N) :
    (H:ℝ)*K ≤ (N:ℝ)^(1-1/(k:ℝ)) := by
  have h := upper_power hk hn (show (0:ℝ)<1 by norm_num)
  rw [Real.rpow_one] at h
  rw [Real.rpow_sub (by positivity),Real.rpow_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by exact_mod_cast hv)

theorem ready (h : IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∃ (D : ℕ) (β : ℝ), 1 ≤ D ∧ 0 < β ∧ ∀ᶠ G in atTop, Ready G k d D α β := by
  obtain ⟨D,M,ht⟩ := batches h (γ := 1/(k:ℝ)) (α := α/k) (by positivity) (by positivity)
  refine ⟨D+1,α/k/4,by omega,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 1] with G hg hG
  intro N H K E T hn hh hk' hv he hf hb hc
  have hg' := (Nat.le_mul_of_pos_left G (Nat.mul_pos hh hk')).trans hv
  have hm := hG.trans_le hg'
  obtain ⟨a,b,hab⟩ := he.box hf
  obtain ⟨W,hw⟩ := ht (hg.trans hg') hm hh hk' (power_area hk hn (by omega) hv) hab hb
    ((upper_power hk hn ha).trans hc)
  refine ⟨⟨W.P,W.Q,W.nodes,W.point,W.inj,W.first.trans (by omega),
    W.second.trans (by omega),W.equations⟩,?_⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hg') (by positivity)).trans hw

theorem card_threshold (ha : 0 < α) (d : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ m : ℕ, (G:ℝ)^α ≤ m → d < m := by
  filter_upwards [((tendsto_rpow_atTop ha).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (d:ℝ))] with G hG
  exact fun _ h => Nat.cast_lt.mp (lt_of_lt_of_le hG h)

theorem lower_exponent (hb : β < α) (d : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ m : ℕ, (G:ℝ)^α ≤ ↑(d*m) → (G:ℝ)^β ≤ m := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (d:ℝ)),
    eventually_gt_atTop 0] with G hG hg
  intro m hm
  change (d:ℝ) ≤ (G:ℝ)^(α-β) at hG
  rw [Nat.cast_mul] at hm
  apply le_of_mul_le_mul_left _ (show 0 < (G:ℝ)^(α-β) by positivity)
  rw [← Real.rpow_add (by positivity),sub_add_cancel]
  exact hm.trans (mul_le_mul_of_nonneg_right hG (by positivity))

end BoxMoments.Patch
