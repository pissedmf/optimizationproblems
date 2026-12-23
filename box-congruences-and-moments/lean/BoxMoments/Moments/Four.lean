module

public import BoxMoments.Pairing.Four

/-!
# The minimum over the three pairings
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Input

variable {q : ℕ} [NeZero q] {ε A : ℝ} (i j k l : Input q)

def base {A ε : ℝ} := A * ((i.H : ℝ) * j.H * k.H * l.H)^ε * (i.norm * j.norm * k.norm * l.norm)

def minimum :=
  min (√(score i j * score k l)) (min (√(score i k * score j l)) (√(score i l * score j k)))

omit [NeZero q] in
theorem base_nonneg (ha : 0 ≤ A) : 0 ≤ base (A := A) (ε := ε) i j k l := by
  unfold base norm
  have := twoNorm_nonneg i.s i.w
  have := twoNorm_nonneg j.s j.w
  have := twoNorm_nonneg k.s k.w
  have := twoNorm_nonneg l.s l.w
  positivity

omit [NeZero q] in
theorem score_nonneg : 0 ≤ score i j := zero_le_one.trans
  ((le_max_left _ _).trans (le_max_left _ _))

theorem one_pairing (u : ZMod q) (ha : 0 ≤ A)
    (h : ∀ x y : Input q, BoxBound x.c y.c x.H y.H (A * vol₂ x.H y.H ^ (ε*2) * score x y)) :
    quadruples i j k l u ≤ base (A := A) (ε := ε) i j k l * √(score i j * score k l) := by
  have hi := pair_norm_bound i j ha (h i j)
  have hk := pair_norm_bound k l ha (h k l)
  have hki : 0 ≤ pairNorm k l := twoNorm_nonneg _ _
  have hii : 0 ≤ pairNorm i j := twoNorm_nonneg _ _
  refine (four_cs _ _ _ _ _).trans ((mul_le_mul hi hk hki (hii.trans hi)).trans_eq ?_)
  unfold base vol₂
  rw [mul_assoc ((i.H : ℝ) * j.H),Real.mul_rpow
    (show 0 ≤ (i.H : ℝ)*j.H by positivity) (show 0 ≤ (k.H : ℝ)*l.H by positivity),
    Real.sqrt_mul (score_nonneg i j)]
  linear_combination
    (↑i.H * ↑j.H : ℝ)^ε * (↑k.H * ↑l.H : ℝ)^ε * √(score i j) * √(score k l) *
      (i.norm * j.norm * k.norm * l.norm) * Real.sq_sqrt ha

theorem three_pairings (u : ZMod q) (ha : 0 ≤ A)
    (h : ∀ x y : Input q, BoxBound x.c y.c x.H y.H (A * vol₂ x.H y.H ^ (ε*2) * score x y)) :
    quadruples i j k l u ≤ base (A := A) (ε := ε) i j k l * minimum i j k l := by
  have hb := base_nonneg (ε := ε) i j k l ha
  rw [minimum,mul_min_of_nonneg _ _ hb,mul_min_of_nonneg _ _ hb]
  refine le_min (one_pairing _ _ _ _ _ ha h) (le_min ?_ ?_)
  · rw [exchange_middle]
    refine (one_pairing i k j l u ha h).trans_eq ?_
    unfold base
    rw [mul_right_comm (i.H : ℝ) (k.H : ℝ) (j.H : ℝ),mul_right_comm i.norm k.norm j.norm]
  · rw [exchange_last,exchange_middle]
    refine (one_pairing i l j k u ha h).trans_eq ?_
    unfold base
    rw [mul_right_comm (i.H : ℝ) (l.H : ℝ) (j.H : ℝ),mul_right_comm i.norm l.norm j.norm,
      mul_right_comm ((i.H : ℝ)*j.H) (l.H : ℝ) (k.H : ℝ),mul_right_comm (i.norm*j.norm) l.norm k.norm]

theorem four_lists (h : TwoLists) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], ∀ i j k l : Input q, ∀ u : ZMod q,
      quadruples i j k l u ≤ C * ((i.H : ℝ) * j.H * k.H * l.H)^ε * minimum i j k l *
        (i.norm * j.norm * k.norm * l.norm) := by
  obtain ⟨C,hC,hc⟩ := h (ε*2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro q inst i j k l u
  rw [mul_right_comm _ (minimum _ _ _ _)]
  exact three_pairings i j k l u (zero_le_one.trans hC)
    (fun x y => hc q x.c y.c x.H y.H x.pos y.pos)

end BoxMoments.Pairing.Input
