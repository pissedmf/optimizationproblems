module

public import BoxMoments.Separate.Costs

/-!
# The loss 3 − 2√2 from comparing two coordinate bounds

It is enough to compare a linear function and a product. We keep
the overlap of the two depths, which can cost one digit at two.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

def κ : ℝ := 3-2*Real.sqrt 2

def loss (a : ℕ) := ⌊κ*a⌋₊

variable {a s t f g : ℕ} {u v : ℝ}

theorem deficit {b d h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hl : d ≤ b-b*u-h) (hr : d ≤ h*u) : d ≤ κ*b := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases hb.eq_or_lt with rfl | hb
  · simpa using hl.trans (by linarith : (0:ℝ)-0*u-h ≤ 0)
  by_cases ht : 2*(Real.sqrt 2-1)*b ≤ h+b*u
  · unfold κ; linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ h+b*u by positivity) (le_of_not_ge ht) 2
  apply le_of_mul_le_mul_right _ hb
  unfold κ
  nlinarith only [hs,sq_nonneg (h-b*u),mul_le_mul_of_nonneg_right hr hb.le,
    congrArg (fun x => x*b^2) he]

theorem one_side (hu : 0 ≤ u) (hv : u ≤ v)
    (hf : (a:ℝ)*v ≤ f) (hg : cost a s (1-u) ≤ g) : a ≤ f+g+loss a := by
  obtain ⟨hs,he⟩ := cost_le.mp hg
  have hm := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg a)).trans hf
  have hh : (s:ℝ) ≤ g := by exact_mod_cast hs
  have h := deficit (d := (a:ℝ)-f-g) (Nat.cast_nonneg a) (Nat.cast_nonneg s) hu
    (by linarith) (by linarith)
  by_cases hl : f+g ≤ a
  · have hg' : a-(f+g) ≤ loss a := Nat.le_floor (by rw [Nat.cast_sub hl,Nat.cast_add]; linarith)
    omega
  omega

theorem mixed (hu : 0 ≤ u) (hv : u ≤ v) (hv' : v ≤ 1)
    (hf : cost a s v ≤ f) (hg : cost a t (1-u) ≤ g) :
    a ≤ f+g+loss a+min s t := by
  have h0 := (cost_le.mp hf).2
  have h1 := (cost_le.mp hg).2
  rcases le_total s t with hs | hs
  · have h2 : (a:ℝ)*v ≤ ↑(s+f) := by rw [Nat.cast_add]; nlinarith
    have := one_side hu hv h2 hg
    omega
  have h2 : (a:ℝ)*(1-u) ≤ ↑(t+g) := by rw [Nat.cast_add]; nlinarith
  have := one_side (sub_nonneg.mpr hv') (sub_le_sub_left hv 1) h2
    (show cost a s (1-(1-v)) ≤ f by simpa using hf)
  omega

/-- The two orientations in the manuscript. -/
theorem compare_costs (a s : ℕ) (hu : 0 ≤ u) (hv : u ≤ v) (hv' : v ≤ 1) :
    a - loss a ≤ min (cost a 0 v + cost a s (1-u)) (cost a s v + cost a 0 (1-u)) := by
  have h₁ := mixed hu hv hv' (le_refl (cost a 0 v)) (le_refl (cost a s (1-u)))
  have h₂ := mixed hu hv hv' (le_refl (cost a s v)) (le_refl (cost a 0 (1-u)))
  omega

theorem shallow (ha : a ≤ 5) : loss a = 0 := by
  have h : 7/5 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hh : (a:ℝ) ≤ 5 := by exact_mod_cast ha
  rw [loss,Nat.floor_eq_zero]
  unfold κ
  rcases Nat.eq_zero_or_pos a with rfl|hp
  · simp
  have hh' := mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr hp)
  linarith

theorem sixth : loss 6 = 1 ∧ cost 6 0 (1/2) + cost 6 2 (1/2) = 5 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg 2
  constructor
  · unfold loss κ
    norm_num
    rw [Nat.floor_eq_iff (by nlinarith)]
    norm_num
    constructor <;> nlinarith
  · norm_num [cost]

end BoxMoments.Separate
