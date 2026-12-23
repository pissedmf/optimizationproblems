module

public import BoxMoments.TriangleMoment.Tile

/-!
# The small and large conductor ranges

The large range uses the square of the original volume. In the
remaining range one power of q pays for the cap, another for
the estimate on each tile.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {H : Index → ℕ} {z : Index → ℤ} {γ ε C L A : ℝ} {N : Powers} {D : Layout}

theorem pay (hh : ∀ i, 0 < H i) (hg : 0 < γ) (he : 4*γ ≤ ε)
    (hq : q ≤ size H univ ^ 2) : (q:ℝ)^γ * (q:ℝ)^γ ≤ volume H ^ ε := by
  have hq' : (q:ℝ) ≤ (volume H)^2 := by
    rw [volume,← size_cast,← Nat.cast_pow]
    exact Nat.cast_le.mpr hq
  rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q))]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hq' (by positivity)).trans ?_
  rw [← Real.rpow_natCast_mul (volume_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le (volume_ge_one hh) (by norm_num; linarith)

theorem near (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Band N)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (z i) (H i)) (w : Index → ℤ → ℂ)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : 4*γ ≤ ε) (hc : 1 ≤ C) (ht : Strict γ γ C)
    (hn : q ≤ size H univ ^ 2) :
    mixed s (fun i => reciprocal (c i)) w ≤
      27 * C * volume H ^ ε * scale (sides H) (indices c) * weightMass s w := by
  have hq' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  have hl := Real.one_le_rpow hq' hg.le
  have hu := (Real.rpow_le_rpow_of_exponent_le hq' hg').trans_eq (Real.rpow_one _)
  refine (tile (hm.full.trans hq.symm) hh hs w hl hu
    (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hl))
    (fun T hh' _ hw hv b V h => ht q c N D T b V hm hq hb hh' hw hv h w)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (zero_le_one.trans (scale_ge_one _ _))) (weightMass_nonneg _ _)
  rw [mul_assoc,mul_assoc C,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pay hh hg he hn) (by linarith)

theorem far (hf : modulus c univ = q) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (z i) (H i)) (w : Index → ℤ → ℂ)
    (he : 0 < ε) (hA : 1 ≤ A) (hp : PairsAt ε A) (hb : EnergyBound 3 2 ε L)
    (hn : size H univ ^ 2 ≤ q) :
    mixed s (fun i => reciprocal (c i)) w ≤
      27 * constant A L * volume H ^ ε * scale (sides H) (indices c) * weightMass s w := by
  have hc := zero_le_one.trans (constant_one hA L)
  have hv := Real.rpow_nonneg (volume_nonneg H) ε
  refine (tile hf hh hs w (le_refl 1) (Nat.one_le_cast.mpr (NeZero.pos q))
    (mul_nonneg hc hv) ?_).trans_eq (by ring)
  intro T ht hl hw _ b V h
  have hu : size T univ ^ 2 ≤ modulus c univ := by
    rw [hf]
    refine le_trans (Nat.pow_le_pow_left ?_ _) hn
    exact prod_le_prod (fun i _ => hl i)
  rw [mixed_profile]
  have hb' : EnergyBound 3 (↑(2:ℕ)) ε L := by simpa
  have hm := large_joint hb' (by decide) hq ht h hw hu he.le hA hp w
  simp only [Nat.cast_ofNat] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (volume_nonneg _) (volume_mono hl) he.le) hc) (weightMass_nonneg _ _))

end BoxMoments.TriangleMoment
