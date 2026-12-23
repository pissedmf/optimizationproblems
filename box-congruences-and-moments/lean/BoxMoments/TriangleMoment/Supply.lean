module

public import BoxMoments.TriangleMoment.Scale

/-!
# Uniform supplies for the fourth and fifth power estimates
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {γ ε A C : ℝ} {q : ℕ} {H : Index → ℕ}

theorem Margin.volume_le (h : Margin H γ q) (hq : 1 ≤ q) (hg : 0 < γ) :
    volume H ≤ q := by
  exact (le_mul_of_one_le_right (volume_nonneg H)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hq) hg.le)).trans h

theorem aux_le (hq : 1 ≤ q) (hg : γ ≤ 1) : auxiliary γ q ≤ q := by
  apply Nat.ceil_le.mpr
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast (α := ℝ) |>.mpr hq)
    (show γ/100 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

theorem supply (hi : ∀ d, IntegralSupply d) (hp : PairsAt ε A) (ha : 1 ≤ A) (hc : A ≤ C)
    (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∀ᶠ q : ℕ in atTop, ∀ H : Index → ℕ, (∀ i, 0 < H i) → Margin H γ q →
      ∃ G k : ℕ, ∃ K : ℝ, Supply G k H K ∧ q ≤ G^k ∧ 8 * size H univ * G^4 ≤ q ∧
        K^2 = C * (q:ℝ)^ε := by
  obtain ⟨k,hk,hk'⟩ := power hg
  obtain ⟨d,hd⟩ := CubeRatios.ready hi hk (half_pos he)
  filter_upwards [(aux_atTop hg).eventually hd,room hg,eventually_ge_atTop 1] with q hr hu hq
  intro H hh hv
  have hc' := ha.trans hc
  have hn : 0 ≤ C := zero_le_one.trans hc'
  let K := √(C * (q:ℝ)^ε)
  have hK : K^2 = C * (q:ℝ)^ε := Real.sq_sqrt (by positivity)
  refine ⟨auxiliary γ q,k,K,⟨hh,⟨ε,A,he.le,ha,hp,?_⟩,⟨d,ε/2,hr,?_⟩⟩,hk' q hq,
    hv.strict hu,hK⟩
  · rw [hK]
    exact mul_le_mul hc (Real.rpow_le_rpow (volume_nonneg _) (hv.volume_le hq hg) he.le)
      (Real.rpow_nonneg (volume_nonneg _) _) hn
  apply Real.le_sqrt_of_sq_le
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show ε/2 * (↑(2:ℕ):ℝ) = ε by norm_num]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (aux_le hq hg')) he.le).trans
    (le_mul_of_one_le_left (by positivity) hc')

end BoxMoments.TriangleMoment
