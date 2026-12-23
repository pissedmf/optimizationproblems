module

public import BoxMoments.Scaling.Orders

/-!
# Passing to the order used by the finite path criterion

Infinitesimal changes in valuation make no difference to the cut at
a real level. The resulting ring of integral elements may be larger
than the ring dominating the special fibre.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Scaling

open Witness Cluster

structure Scale (L : Type*) [Field L] extends Gauge L where
  dual : ∀ {x : L} {r : ℝ}, ¬ high x r → ∃ t < r, high x⁻¹ (-t)
  closed : ∀ {x : L} {r : ℝ}, (∀ t < r, high x t) → high x r

namespace Mark

variable {L : Type*} [Field L] [IsAlgClosed L] (M : Mark L)

theorem dual {x : L} {r : ℝ} (hn : ¬M.high x r) :
    ∃ t < r, M.high x⁻¹ (-t) := by
  unfold high at hn
  push Not at hn
  obtain ⟨q,hq,hx⟩ := hn
  obtain ⟨t,ht,ht'⟩ := exists_between hq
  exact ⟨t,ht',M.inverse (fun he => hx.not_ge (he q ht))⟩

theorem root_bound (x : L) (n : ℕ) (r : ℝ) (hn : 0 < n)
    (h : M.high (x^n) (n*r)) : M.high x r := by
  by_contra he
  have hx : x ≠ 0 := fun h0 => he (by rw [h0]; exact M.orders.zero _)
  obtain ⟨t,ht,hh⟩ := M.dual he
  have hu := M.product h (M.orders.pow n hh)
  rw [← mul_pow,mul_inv_cancel₀ hx,one_pow] at hu
  exact M.strict (by nlinarith [Nat.cast_pos (α := ℝ) |>.mpr hn]) hu

def coarsen : ValuationSubring L where
  carrier := {x | M.high x 0}
  zero_mem' := M.orders.zero 0
  one_mem' := M.orders.one
  add_mem' := fun h g => M.orders.add h g
  neg_mem' := fun h => M.orders.neg h
  mul_mem' := fun h g => show M.high _ 0 from by simpa only [add_zero] using M.product h g
  mem_or_inv_mem' x := (M.V.mem_or_inv_mem x).imp M.integral M.integral

def scale : Scale L where
  toOrders := M.orders
  ring := M.coarsen
  integral _ := Iff.rfl
  root := M.root_bound
  strict _ h := M.strict h
  dual := M.dual
  closed h q hq := by
    obtain ⟨t,ht,ht'⟩ := exists_between hq
    exact h t ht' q ht

theorem norm_neg (q : ℚ) : M.norm (-q) = (M.norm q)⁻¹ := by
  apply mul_left_cancel₀ (M.positive q).ne'
  rw [← M.norm_add,add_neg_cancel,M.norm_zero,mul_inv_cancel₀ (M.positive q).ne']

theorem marked : M.scale.high M.s 1 ∧ M.scale.high M.s⁻¹ (-1) := by
  constructor
  · intro q h
    rw [← M.norm_one]
    exact (M.decreasing (by exact_mod_cast h : q < 1)).le
  intro q h
  rw [map_inv₀,← M.norm_one,← M.norm_neg]
  exact (M.decreasing (by exact_mod_cast h : q < -1)).le

end Mark

end BoxMoments.Scaling
