module

public import BoxMoments.Scaling.Gauge

/-!
# Finite orders, leading terms and cancellation
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Scaling.Scale

variable {L : Type*} [Field L] {D : Scale L} {x y : L} {r t : ℝ}

structure Exact (D : Scale L) (x : L) (r : ℝ) : Prop where
  nz : x ≠ 0
  high : D.high x r
  reciprocal : D.high x⁻¹ (-r)

theorem order_le (hx : x ≠ 0) (h : D.high x t) (g : D.high x⁻¹ (-r)) : t ≤ r := by
  by_contra! hn
  have he := D.mul h g
  rw [mul_inv_cancel₀ hx] at he
  exact D.strict _ (by linarith) he

theorem Exact.bound (h : D.Exact x r) (g : D.high x t) : t ≤ r :=
  order_le h.nz g h.reciprocal

theorem Exact.iff (h : D.Exact x r) : D.high x t ↔ t ≤ r :=
  ⟨h.bound,fun ht => D.lower h.high ht⟩

theorem exact_of_bound (h : D.high x r) (hu : ∀ t, D.high x t → t ≤ r) : D.Exact x r := by
  have hx : x ≠ 0 := by
    intro hx
    have hh := hu (r+1) (hx ▸ D.zero _)
    linarith
  refine ⟨hx,h,?_⟩
  by_contra hn
  obtain ⟨u,hl,he⟩ := D.dual hn
  rw [inv_inv] at he
  linarith only [hl,hu _ he]

theorem finite (h : D.high x r) (hu : ¬D.high x t) : ∃ a, D.Exact x a := by
  let S := {s | D.high x s}
  have hb : BddAbove S := ⟨t,fun _ hs => le_of_not_gt fun hg => hu (D.lower hs hg.le)⟩
  have hp : S.Nonempty := ⟨r,h⟩
  refine ⟨sSup S,exact_of_bound (D.closed ?_) fun _ ha => le_csSup hb ha⟩
  intro c hc
  obtain ⟨a,ha,hl⟩ := (lt_csSup_iff hb hp).mp hc
  exact D.lower ha hl.le

theorem Exact.inv (h : D.Exact x r) : D.Exact x⁻¹ (-r) :=
  ⟨inv_ne_zero h.nz,h.reciprocal,by rw [inv_inv,neg_neg]; exact h.high⟩

theorem Exact.mul (h : D.Exact x r) (g : D.Exact y t) : D.Exact (x*y) (r+t) :=
  ⟨mul_ne_zero h.nz g.nz,D.mul h.high g.high,by
    rw [mul_inv,neg_add]
    exact D.mul h.reciprocal g.reciprocal⟩

theorem Exact.pow (h : D.Exact x r) (n : ℕ) : D.Exact (x^n) (n*r) :=
  ⟨pow_ne_zero _ h.nz,D.toOrders.pow _ h.high,by
    rw [← inv_pow,← mul_neg]
    exact D.toOrders.pow n h.reciprocal⟩

theorem Exact.zpow (h : D.Exact x r) (n : ℤ) : D.Exact (x^n) (n*r) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc,Int.cast_negSucc,neg_mul]
    simpa using (h.pow (n+1)).inv

theorem Exact.add_more (h : D.Exact x r) (hy : D.high y t) (ht : r < t) :
    D.Exact (x+y) r := by
  apply exact_of_bound (D.add h.high (D.lower hy ht.le))
  intro b hb
  have he := D.sub (D.lower hb (min_le_left b t)) (D.lower hy (min_le_right b t))
  rw [add_sub_cancel_right] at he
  exact (min_le_iff.mp (h.bound he)).resolve_right ht.not_ge

theorem Exact.cancel (h : D.Exact x r) {b : ℝ} (he : D.high (x*y) b) : D.high y (b-r) := by
  have hh := D.mul h.reciprocal he
  rwa [inv_mul_cancel_left₀ h.nz,add_comm,← sub_eq_add_neg] at hh

theorem Exact.root (n : ℕ) (hn : 0 < n) (h : D.Exact (x^n) (n*r)) : D.Exact x r := by
  have he := h.reciprocal
  rw [← inv_pow,← mul_neg] at he
  exact ⟨fun hz => h.nz (by rw [hz,zero_pow hn.ne']),D.root _ n r hn h.high,
    D.root _ n _ hn he⟩

end BoxMoments.Scaling.Scale
