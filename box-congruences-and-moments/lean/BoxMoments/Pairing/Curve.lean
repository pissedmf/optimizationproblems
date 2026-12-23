module

public import BoxMoments.Pairing.Refinement
public import BoxMoments.Patches.Chart

/-!
# The planar equation of a two-list fibre
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Pairing

open Patch

variable {q h p H K a b : ℕ} [NeZero q] {c d u : ZMod q} {e : ℤ × ℤ}

def curve (c d u : ZMod q) : Form :=
  C (c.val : ℤ) * X 1 + C (d.val : ℤ) * X 0 - C (u.val : ℤ) * (X 0 * X 1)

omit [NeZero q] in
theorem curve_degree (c d u : ZMod q) : (curve c d u).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le <;> apply (totalDegree_mul _ _).trans <;>
      rw [totalDegree_C,totalDegree_X] <;> decide
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_mul _ _).trans (by simp)

omit [NeZero q] in
theorem clear_phase (hx : IsUnit (e.1 : ZMod q)) (hy : IsUnit (e.2 : ZMod q))
    (he : phase c d e = u) :
    c * e.2 + d * e.1 = u * ((e.1 : ZMod q) * e.2) := by
  rw [← he,phase,target,reciprocal,reciprocal,add_mul,
    mul_assoc c,← mul_assoc (e.1 : ZMod q)⁻¹,ZMod.inv_mul_of_unit _ hx,one_mul,
    mul_assoc d,mul_comm (e.1 : ZMod q) (e.2 : ZMod q),
    ← mul_assoc (e.2 : ZMod q)⁻¹,ZMod.inv_mul_of_unit _ hy,one_mul]

theorem curve_main (hx : IsUnit (e.1 : ZMod q)) (hy : IsUnit (e.2 : ZMod q))
    (he : phase c d e = u) : satisfies q (curve c d u) e := by
  simpa only [satisfies,curve,_root_.map_add,_root_.map_mul,_root_.map_sub,
    substitute_C,substitute_first,substitute_second,Int.cast_natCast,ZMod.natCast_zmod_val,
    sub_eq_zero] using clear_phase hx hy he

theorem curve_smooth (hf : Full c d) (hx : IsUnit (e.1 : ZMod q))
    (hy : IsUnit (e.2 : ZMod q)) (he : phase c d e = u) :
    smooth q (curve c d u) e := by
  intro p hp hd
  have he' := congrArg (ZMod.castHom hd (ZMod p)) (clear_phase hx hy he)
  simp only [_root_.map_add,_root_.map_mul,_root_.map_intCast] at he'
  simp only [← red_eq hd] at he'
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  simp only [curve,map_sub,map_add,pderiv_C,pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),Derivation.leibniz,
    smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,
    _root_.map_mul,substitute_C,substitute_first,substitute_second,
    Int.cast_natCast,sub_eq_zero] at h0 h1
  unfold red at he'
  have hz : red p c = 0 := by
    unfold red
    apply (red_input hd hy).mul_right_cancel
    rw [zero_mul]
    linear_combination he' - (e.1 : ZMod p) * h0
  have hz' : red p d = 0 := by
    unfold red
    apply (red_input hd hx).mul_right_cancel
    rw [zero_mul]
    linear_combination he' - (e.2 : ZMod p) * h1
  exact hf.no_common hp.one_lt hd hz hz'

end BoxMoments.Pairing
