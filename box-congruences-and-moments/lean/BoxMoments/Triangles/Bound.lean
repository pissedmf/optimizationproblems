module

public import BoxMoments.Triangles.Barrier

/-!
# A subpower bound for triangular systems

A compulsory product larger than the box by a power rules out
a moving triple. A short pair or a suitable central mixed term
allows the extraction of such a triple from a large set.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Triangle

open Patch Filter

variable {T : Triangle} {E : Points} {X Y Z G k d : ℕ} {α δ : ℝ}

theorem no_curve (hf : FixedBound G k (δ/2)) (hd : 0 < δ)
    (ht : ∀ u : ℕ, (G:ℝ)^δ ≤ u → d < u) (hg : 3*(d+1) < G)
    (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z) (hb : T.Barrier X Y Z G)
    (h : ∃ V : T.Curve E d, (G:ℝ)^δ ≤ V.nodes.card) : False := by
  obtain ⟨V,hV⟩ := h
  have hp : (1:ℝ) < G := by exact_mod_cast (show 1 < G by omega)
  have hmov : Moving V := (light hf hn hs hb.budget).moving
    ((Real.rpow_lt_rpow_of_exponent_lt hp (half_lt_self hd)).trans_le hV)
  exact hb.excludes hs hmov (ht _ hV) hg

def ShortBound (G k : ℕ) (α : ℝ) :=
  ∀ {T : Triangle} {E : Points} {X Y Z : ℕ},
    T.N ≤ G^k → T.Sites E X Y Z → T.Barrier X Y Z G → T.Short X Y Z G →
    (E.card:ℝ) < (G:ℝ)^α

theorem short_bound (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G in atTop, ShortBound G k α := by
  obtain ⟨d,δ,_,hd,he⟩ := short h hk ha
  filter_upwards [he,fixed_bound (h 2) hk (half_pos hd),card_threshold hd d,
    eventually_gt_atTop (3*(d+1))] with G hG hf ht hg
  intro T E X Y Z hn hs hb hh
  exact lt_of_not_ge fun hc => no_curve hf hd ht hg hn hs hb (hG hn hs hb.budget hh hc)

def Centered (T : Triangle) (X Y Z G : ℕ) :=
  ∃ (S : Frame) (J : S.System), J.triangle = T ∧ X*Y*Z^2*G^4 ≤ S.T*S.L*S.R

def CenterBound (G k : ℕ) (α : ℝ) :=
  ∀ {T : Triangle} {E : Points} {X Y Z : ℕ},
    T.N ≤ G^k → T.Sites E X Y Z → T.Barrier X Y Z G → T.Centered X Y Z G →
    (E.card:ℝ) < (G:ℝ)^α

theorem center_bound (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G in atTop, CenterBound G k α := by
  obtain ⟨d,θ,δ,_,hθ,hd,he⟩ := wide h hk ha
  filter_upwards [he,fixed_bound (h 2) hk (half_pos hd),card_threshold hd d,
    eventually_gt_atTop (3*(d+1)),short_bound h hk ha,fixed_bound (h 2) hk hθ]
    with G hG hf ht hg hshort hfix
  intro T E X Y Z hn hs hb hh
  by_cases hl : T.Short X Y Z G
  · exact hshort hn hs hb hl
  obtain ⟨S,J,rfl,hv⟩ := hh
  have hw : S.Wide X Y Z (G^2) := by
    refine ⟨hs.x,hs.y,hs.z,pow_pos (by omega : 0 < G) _,?_,?_,by rwa [← pow_mul]⟩
    · exact lt_of_not_ge fun hu => hl (Or.inr (Or.inr (by rwa [mul_comm Z X])))
    exact lt_of_not_ge fun hu => hl (Or.inr (Or.inl hu))
  exact lt_of_not_ge fun hc => no_curve hf hd ht hg hn hs hb
    (hG (J := J) hn hw hs.box hs.solves hc (hfix hn hs hb.budget.xy))

def Applicable (T : Triangle) (X Y Z G : ℕ) :=
  T.Short X Y Z G ∨ T.Centered X Y Z G ∨ T.rotate.Centered Y Z X G ∨
    T.rotate.rotate.Centered Z X Y G

def Bound (G k : ℕ) (α : ℝ) :=
  ∀ {T : Triangle} {E : Points} {X Y Z : ℕ},
    T.N ≤ G^k → T.Sites E X Y Z → T.Barrier X Y Z G → T.Applicable X Y Z G →
    (E.card:ℝ) < (G:ℝ)^α

theorem bound (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∀ᶠ G in atTop, Bound G k α := by
  filter_upwards [short_bound h hk ha,center_bound h hk ha] with G hu hv
  intro T E X Y Z hn hs hb hh
  rcases hh with hh|hh|hh|hh
  · exact hu hn hs hb hh
  · exact hv hn hs hb hh
  · simpa only [rot_card] using hv (T.rotate_N.trans_le hn) hs.rotate hb.rotate hh
  simpa only [rot_card] using hv (T.rotate.rotate_N.trans_le (T.rotate_N.trans_le hn))
    hs.rotate.rotate hb.rotate.rotate hh

end BoxMoments.Periods.Triangle
