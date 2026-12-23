module

public import BoxMoments.CubeRatios.Matched

/-!
# Uniform quantitative estimates for profiles in fixed classes
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Patch Periods Periods.Triangle Finset Filter

variable {G k d p r s X Y Z : ℕ} {α : ℝ}

structure Ready (G k d : ℕ) (α : ℝ) : Prop where
  large : 3*(d+1) ≤ G
  exponent : 0 < α
  extra : 9 ≤ (G:ℝ)^(α/4)
  curves : CubeExtraction G k d (α/4)
  quotients : ValuesBound G k (α/4)
  triangles : Bound G k (α/4)

theorem ready (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∃ d, ∀ᶠ G in atTop, Ready G k d α := by
  have he : 0 < α/4 := by positivity
  obtain ⟨d,_,hd⟩ := cubes h hk he
  have hv := values_bound (rational_values (by decide : Nat.Coprime 1 2) (h _)) hk he
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop (3*(d+1)),hd,hv,bound h hk he,
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (9:ℝ))] with G hg hc ht hb hu
  exact ⟨hg,ha,hu,hc,ht,hb⟩

theorem Ready.total (h : Ready G k d α) {B : ℝ} (hb : B ≤ 8*((G:ℝ)^(α/4))^2) :
    (1+B)*(G:ℝ)^(α/4) ≤ (G:ℝ)^α := by
  let L := (G:ℝ)^(α/4)
  have hl : 9 ≤ L := h.extra
  calc
    _ ≤ (1+8*L^2)*L := mul_le_mul_of_nonneg_right (by gcongr) (by linarith)
    _ ≤ (L*L^2)*L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ L-9 by linarith) (sq_nonneg L)]
    _ = L^4 := by ring
    _ = _ := by
      unfold L
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_ofNat,
        show α/4*4 = α by ring]

variable {γ : Type*} [DecidableEq γ] [Fintype γ] {E : Points} {z : Triple → γ}
  {I J K : Finset ℤ}

theorem count (h : Ready G k d α) (he : E ⊆ I ×ˢ (J ×ˢ K))
    (hc : ∀ i, ((fibre E z i).card:ℝ) ≤ (G:ℝ)^(α/4)) (w v a : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight v a)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J v * twoNorm K a)) := by
  have hg := h.large
  have hG : (1:ℝ) ≤ G := by exact_mod_cast (show 1 ≤ G by omega)
  rw [← pair_norm J K,← pair_norm]
  exact profNorm_count _ _ (Real.one_le_rpow hG h.exponent.le)
    (fun i => (hc i).trans (Real.rpow_le_rpow_of_exponent_le hG
      (by linarith [h.exponent]))) he

variable [NeZero p] {a b : ZMod (p^2)} {L : Outer s} {R : Outer r}

theorem profile (h : Ready G k d α) (he : E ⊆ I ×ˢ (J ×ˢ K))
    (hp : p.Prime) (ho : 2 < p) (hr : r.Prime) (hs : s.Prime)
    (hn : r ≤ G^k) (hm : s ≤ G^k)
    (hc : Control E z (tags G d X Y Z a b L R) ((G:ℝ)^(α/4))) (w v u : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight v u)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J v * twoNorm K u)) := by
  apply (hc.profile w v u he (le_trans (by norm_num) h.extra)).trans
  exact mul_le_mul_of_nonneg_right (h.total (tags_le h.quotients hp ho hr hs hn hm L R))
    (mul_nonneg (twoNorm_nonneg _ _) (mul_nonneg (twoNorm_nonneg _ _) (twoNorm_nonneg _ _)))

end BoxMoments.CubeRatios
