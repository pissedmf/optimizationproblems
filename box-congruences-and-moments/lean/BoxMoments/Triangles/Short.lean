module

public import BoxMoments.Triangles.Compose

/-!
# Extracting a curve when one edge has small area
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {X Y Z d n k G : ℕ} {E : Points} {α β δ : ℝ}

theorem short_pair (h₁ : Ready G k 2 d α β) (h₂ : Ready G k (2*d) n β δ)
    (hd : 1 ≤ d) (hg : 3*(d+1) ≤ G)
    (ht : ∀ u : ℕ, (G:ℝ)^β ≤ u → d < u) (hf : Light E ((G:ℝ)^(β/2)))
    (hb : 0 < β) (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z)
    (hv : T.Cost X Y Z G) (hh : X*Y*G^2 ≤ T.M) (hc : (G:ℝ)^α ≤ E.card) :
    ∃ V : T.Curve E (d*n), (G:ℝ)^δ ≤ V.nodes.card := by
  obtain ⟨he,hx,hy,htest⟩ := hs.pair
  have ha := (Nat.le_mul_of_pos_right T.M T.hl).trans
    ((Nat.le_mul_of_pos_right _ T.hr).trans hn)
  have hr : (1:ℝ) < G := by exact_mod_cast (show 1 < G by omega)
  have hu := (Nat.mul_le_mul_left (X*Y) (show G ≤ G^2 by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))).trans hh
  obtain ⟨W,hw⟩ := h₁ ha hs.x hs.y hu hx hy htest (by rw [he]; exact hc)
  obtain ⟨hp,hq⟩ := first_moving W hf
    ((Real.rpow_lt_rpow_of_exponent_lt hr (half_lt_self hb)).trans_le hw)
  obtain ⟨m,hm,_,hprice,harea⟩ := hv.exists_price
  obtain ⟨B,hB,hw',hs'⟩ := span_pair hp hq W.first W.second (ht _ hw)
    (hx.pull _ W.point) (hy.pull _ W.point) (hprice hp hq (primary W))
  have hl := lift_area hm hs.third hg hs' harea
  have hsize : T.L*T.R ≤ G^k := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ T.hm)).trans hn
  obtain ⟨hf₁,hf₂⟩ := above_box W hs hw'
  obtain ⟨U,hU⟩ := h₂ hsize hB hs.z hl hf₁ hf₂ (above_batch W hs hd)
    (hw.trans (Nat.cast_le.mpr (above_size W)))
  obtain ⟨V,hV⟩ := compose W U hd
  exact ⟨V,by rw [hV]; exact hU⟩

def Short (T : Triangle) (X Y Z G : ℕ) :=
  X*Y*G^2 ≤ T.M ∨ Y*Z*G^2 ≤ T.R ∨ Z*X*G^2 ≤ T.L

def ShortExtraction (G k d : ℕ) (α δ : ℝ) :=
  ∀ {T : Triangle} {E : Points} {X Y Z : ℕ},
    T.N ≤ G^k → T.Sites E X Y Z → T.Budget X Y Z G → T.Short X Y Z G →
    (G:ℝ)^α ≤ E.card → ∃ V : T.Curve E d, (G:ℝ)^δ ≤ V.nodes.card

theorem short (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∃ (D : ℕ) (δ : ℝ), 1 ≤ D ∧ 0 < δ ∧ ∀ᶠ G in atTop, ShortExtraction G k D α δ := by
  obtain ⟨d,β,hd,hβ,h₁⟩ := ready (h 2) hk ha
  obtain ⟨n,δ,hn,hδ,h₂⟩ := ready (h (2*d)) hk hβ
  refine ⟨d*n,δ,Nat.mul_pos hd hn,hδ,?_⟩
  filter_upwards [h₁,h₂,card_threshold hβ d,eventually_ge_atTop (3*(d+1)),
    fixed_bound (h 2) hk (half_pos hβ)] with G hu hv ht hg hf
  intro T E X Y Z hm hs hb hh hc
  have hey {T : Triangle} {E : Points} {X Y Z : ℕ}
      (hm : T.N ≤ G^k) (hs : T.Sites E X Y Z) (hb : T.Budget X Y Z G)
      (hh : X*Y*G^2 ≤ T.M) (hc : (G:ℝ)^α ≤ E.card) :=
    short_pair hu hv hd hg ht (light hf hm hs hb) hβ hm hs hb.xy hh hc
  rcases hh with hh|hh|hh
  · exact hey hm hs hb hh hc
  · obtain ⟨W,hw⟩ := hey (T.rotate_N.trans_le hm) hs.rotate hb.rotate hh (by rwa [rot_card])
    exact ⟨back W,hw⟩
  obtain ⟨W,hw⟩ := hey (T.rotate.rotate_N.trans_le (T.rotate_N.trans_le hm))
    hs.rotate.rotate hb.rotate.rotate hh (by rwa [rot_card,rot_card])
  exact ⟨back (back W),hw⟩

end BoxMoments.Periods.Triangle
