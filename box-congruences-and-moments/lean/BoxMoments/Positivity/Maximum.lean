module

public import BoxMoments.Positivity.Variation
public import BoxMoments.Positivity.Gain

/-!
# One curve at a volume maximum

If the volume cannot increase towards any of the shifted endpoints,
a sufficiently close approximant yields a single curve negative on
every original endpoint. Finiteness is used before choosing the model.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity.Data

variable {d : ℕ} {E : Set (V d)} {C : Set (Test d)} (P : Data E C)
    {I : Type*} [Finite I]

theorem large_degree {G Z : V d} {t h : ℝ} (m : P.Chart G)
    (hh : 0 ≤ h) (ht : 2 * ((P.p:ℝ)+1) * h ≤ t)
    (hz : P.vol (G-h • P.A) ≤ 0) (hm : 0 < m.mass) (hc : 0 ≤ m.c Z) :
    2*m.mass ≤ m.r * m.c (Z + t • P.A) := by
  have a := P.backwards m hh hz
  have hp : 0 ≤ m.r * m.c P.A := by
    by_contra! hn
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hh hn.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (P.p:ℝ)+1) h₁
    exact hm.not_ge (a.trans h₂)
  have b := mul_le_mul_of_nonneg_right ht hp
  rw [map_add,map_smul,smul_eq_mul]
  linarith [mul_nonneg m.scale.le hc]

theorem at_maximum (Z : I → V d) {G : V d} {t h : ℝ}
    (hh : 0 ≤ h) (ht : 2 * ((P.p:ℝ)+1) * h ≤ t)
    (hz : P.vol (G-h • P.A) ≤ 0) (hv : 0 < P.vol G)
    (hmax : ∀ i (s : ℝ), 0 ≤ s → s ≤ 1 →
      P.vol ((1-s) • G + s • (Z i + t • P.A)) ≤ P.vol G) :
    ∃ c ∈ C, ∀ i, c (Z i) < 0 := by
  choose H hH hG hL hX using fun i => P.twist G (Z i + t • P.A)
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => P.top (H i + H i))).bddAbove
  obtain ⟨s,hs,hu,h₁,h₂⟩ := small_step P.p hv (le_max_left 0 b)
  let δ := min (P.vol G / 2) (((P.p:ℝ)+1) * s * P.vol G / 8)
  obtain ⟨m,hm⟩ := P.fujita G hv δ (by unfold δ; positivity)
  have h₃ : P.vol G / 2 < m.mass := by
    have : δ ≤ P.vol G / 2 := min_le_left _ _
    linarith
  have h₄ : P.vol G-m.mass < ((P.p:ℝ)+1) * s * P.vol G / 8 := by
    have : δ ≤ ((P.p:ℝ)+1) * s * P.vol G / 8 := min_le_right _ _
    linarith
  refine ⟨m.c,m.member,fun i => ?_⟩
  by_contra! hi
  have e := P.large_degree m hh ht hz (by linarith) hi
  have b' : P.top (H i + H i) ≤ max 0 b :=
    (hb (Set.mem_range_self i)).trans (le_max_right _ _)
  have f := (mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ (P.p:ℝ) * s)).trans h₂
  have g := gain P.p hv h₃ h₄ e hs hu h₁ f
  have j := P.forward m (hH i) (hG i) (hL i) (hX i) hs.le hu
  exact g.not_ge (j.trans (hmax i s hs.le hu))

end BoxMoments.Positivity.Data
