module

public import BoxMoments.Scaling.Rational

/-!
# The order filtration relative to the chosen parameter
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Scaling.Mark

open Witness

variable {L : Type*} [Field L] [IsAlgClosed L] (M : Mark L)

def high (x : L) (r : ℝ) := ∀ q : ℚ, (q:ℝ) < r → M.V.valuation x ≤ M.norm q

theorem integral {x} (h : x ∈ M.V) : M.high x 0 := by
  intro q hq
  have hh : q < 0 := by exact_mod_cast hq
  exact ((M.V.valuation_le_one_iff x).mpr h).trans (M.norm_zero ▸ (M.decreasing hh).le)

theorem product {x y : L} {r t : ℝ} (hx : M.high x r) (hy : M.high y t) :
    M.high (x*y) (r+t) := by
  intro q hq
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (show (q:ℝ) - t < r by linarith)
  have he : ((q-p:ℚ):ℝ) < t := by rw [Rat.cast_sub]; linarith
  have hh := mul_le_mul' (hx p hp') (hy (q-p) he)
  rw [map_mul]
  rwa [← M.norm_add,add_sub_cancel] at hh

theorem inverse {x : L} {r : ℝ} (hn : ¬M.high x r) : M.high x⁻¹ (-r) := by
  unfold high at hn
  push Not at hn
  obtain ⟨q,hq,hx⟩ := hn
  intro p hp
  have h : p+q < 0 := by exact_mod_cast (show (p:ℝ) + (q:ℝ) < 0 by linarith)
  have ht := M.decreasing h
  rw [M.norm_zero,M.norm_add] at ht
  have hv : 0 < M.V.valuation x := (M.positive q).trans hx
  rw [map_inv₀,inv_le_iff_one_le_mul₀ hv]
  exact ht.le.trans (mul_le_mul' le_rfl hx.le)

def orders : Orders L where
  high := M.high
  zero r q _ := by rw [map_zero]; exact zero_le
  integer z := M.integral (intCast_mem M.V z)
  lower h ht q hq := h q (hq.trans_le ht)
  add h g q hq := (M.V.valuation.map_add _ _).trans (max_le (h q hq) (g q hq))
  mul h g := M.product h g

theorem strict {r : ℝ} (hr : 0 < r) : ¬M.high 1 r := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
  have h := M.decreasing (show 0 < q by exact_mod_cast hq)
  rw [M.norm_zero] at h
  intro hh
  exact h.not_ge (by simpa using hh q hq')

end BoxMoments.Scaling.Mark
