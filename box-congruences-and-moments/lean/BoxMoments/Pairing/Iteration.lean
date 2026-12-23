module

public import BoxMoments.Pairing.Layer

/-!
# Termination and the exponent budget of the profile iteration
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q a b h : ℕ} [NeZero q] {c d : ZMod q} {S T s t : Finset ℤ}
  {E : Points} {G B γ η : ℝ}

theorem iteration (hl : Layers S T c d a b G B) (hg : 0 ≤ G) (hb : 1 ≤ B)
    (w v : ℤ → ℂ) (n : ℕ) (st : State S T c d a b h s t E)
    (hx : (q : ℝ) < h * G^n) :
    profNorm E (phase c d) (pairWeight w v) ≤ (2*B^2)^n * (twoNorm s w * twoNorm t v) := by
  induction n generalizing h s t E with
  | zero =>
    rw [pow_zero,mul_one] at hx
    exact False.elim (hx.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) st.hd)))
  | succ n ih =>
    rw [pow_succ]
    have ha := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)
      (one_le_pow₀ hb (n := 2))) (n := n)
    refine layer_norm st (hl _ _ _ _ st) hb ha w v ?_
    intro r hr s t E hf
    apply ih hf
    rw [pow_succ',← mul_assoc] at hx
    exact hx.trans_le (mul_le_mul_of_nonneg_right hr (pow_nonneg hg _))

def rounds (γ : ℝ) := ⌊2/γ⌋₊ + 1

theorem rounds_pos (γ : ℝ) : 0 < rounds γ := Nat.succ_pos _

omit [NeZero q] in
theorem rounds_gain (hq : 1 < q) (hg : 0 < γ) :
    (q : ℝ) < ((q : ℝ)^(γ/2))^rounds γ := by
  have hr : 2/γ < (rounds γ : ℝ) := by
    simpa only [rounds,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2/γ)
  have he : 1 < γ/2 * (rounds γ : ℝ) := by
    have := (div_lt_iff₀ hg).mp hr
    linarith
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hh := Real.rpow_lt_rpow_of_exponent_lt hq' he
  rwa [Real.rpow_one,Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hh

theorem from_layers (hq : 1 < q) (hg : 0 < γ) (hb : 1 ≤ B)
    (hl : ∀ a b, Ordered c d a b → Layers S T c d a b ((q : ℝ)^(γ/2)) B) :
    LocalEstimate S T c d ((2*B^2)^rounds γ) := by
  intro a b ho s hs t ht hc hd E he w v
  have hh := Nat.lcm_dvd ho.left ho.right
  have st : State S T c d a b (Nat.lcm a b) s t E := ⟨hh,dvd_refl _,hs,ht,hc,hd,he⟩
  apply iteration (hl a b ho) (by positivity) hb w v _ st
  exact (rounds_gain hq hg).trans_le (le_mul_of_one_le_left (by positivity)
    (Nat.one_le_cast.mpr (Nat.pos_of_dvd_of_pos hh (NeZero.pos _))))

omit [NeZero q] in
theorem exponent_cost {n : ℕ} (hn : 0 < n) :
    (2*((q : ℝ)^(η/(2*n)))^2)^n = 2^n * (q : ℝ)^η := by
  have hnp : (n : ℝ) ≠ 0 := by positivity
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 2
  push_cast
  field_simp

theorem LocalEstimate.mono {A B : ℝ} (h : LocalEstimate S T c d A) (he : A ≤ B) :
    LocalEstimate S T c d B := by
  intro a b ho s hs t ht hc hd E hE w v
  exact (h _ _ ho _ hs _ ht hc hd _ hE w v).trans
    (mul_le_mul_of_nonneg_right he (mul_nonneg (twoNorm_nonneg _ _) (twoNorm_nonneg _ _)))

theorem trivial_profile {H K : ℕ} {a b : ℤ} (hb : 1 ≤ B) (hv : vol₂ H K ≤ B) :
    LocalEstimate (units q a H) (units q b K) c d B := by
  intro i j _ s hs t ht _ _ E hE w v
  have he : E ⊆ s ×ˢ t := hE.trans (filter_subset _ _)
  have hc : ∀ u, ((fibre E (phase c d) u).card : ℝ) ≤ B := by
    intro u
    refine le_trans ?_ hv
    have hf := card_le_card (((filter_subset _ _ : fibre E (phase c d) u ⊆ E).trans he).trans
      (product_subset_product (hs.trans (units_subset _ _ _)) (ht.trans (units_subset _ _ _))))
    rw [card_product,card_interval,card_interval] at hf
    unfold vol₂
    exact_mod_cast hf
  have hh := profNorm_count _ (pairWeight w v) hb hc he
  rwa [pair_norm] at hh

end BoxMoments.Pairing
