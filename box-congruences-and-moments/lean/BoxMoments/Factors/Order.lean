module

public import BoxMoments.Poles.Place

/-!
# Signed orders and Laurent coefficients

At a contact point the target can have either a zero or a pole.
One linear functional selects the original nonzero class modulo all
functions of strictly higher order. Its normalization is immaterial.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Poles.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

def orderSpace (r : ℤ) : Submodule k F where
  carrier := {x | (r : WithTop ℤ) ≤ P.v x}
  zero_mem' := by rw [Set.mem_ofPred_eq,P.v.map_zero]; exact le_top
  add_mem' := fun hx hy => P.v.map_le_add hx hy
  smul_mem' := by
    intro a x hx
    change _ ≤ P.v (a • x)
    by_cases ha : a = 0
    · rw [ha,zero_smul,P.v.map_zero]; exact le_top
    rw [Algebra.smul_def,P.v.map_mul,P.trivial a ha,zero_add]
    exact hx

theorem order_mem {r : ℤ} {x : F} (hx : x ≠ 0) :
    x ∈ P.orderSpace r ↔ r ≤ P.ord x := by
  change _ ≤ P.v x ↔ _
  rw [← P.coe hx,WithTop.coe_le_coe]

theorem compare {x c : F} {m : ℕ} (hc : c ≠ 0) (hm : 0 < m)
    (h : x-c ∈ P.orderSpace (P.ord c + m)) : x ≠ 0 ∧ P.ord x = P.ord c := by
  have ht : P.v c < P.v (x-c) := by
    rw [← P.coe hc]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : P.ord c < P.ord c + m)) h
  have he := P.v.map_eq_of_lt_sub ht
  have hx := P.v.ne_top_iff.mp (show P.v x ≠ ⊤ by rw [he]; exact P.v.ne_top_iff.mpr hc)
  exact ⟨hx,WithTop.coe_injective (by rw [P.coe hx,P.coe hc,he])⟩

theorem normalized {x c : F} {m : ℕ} (hc : c ≠ 0) :
    x-c ∈ P.orderSpace (P.ord c + m) ↔ ((m:ℤ):WithTop ℤ) ≤ P.v (c⁻¹ * x - 1) := by
  have he : c⁻¹ * x - 1 = c⁻¹ * (x - c) := by rw [mul_sub,inv_mul_cancel₀ hc]
  rw [he]
  by_cases hz : x-c = 0
  · rw [hz,mul_zero,P.v.map_zero]
    exact iff_of_true (Submodule.zero_mem _) le_top
  rw [P.order_mem hz,← P.coe (mul_ne_zero (inv_ne_zero hc) hz),WithTop.coe_le_coe,
    P.mul (inv_ne_zero hc) hz]
  have ht := P.mul (inv_ne_zero hc) hc
  rw [inv_mul_cancel₀ hc,P.one] at ht
  omega

theorem freeze {x : F} (hx : x ≠ 0) :
    ∃ f : F →ₗ[k] k, ∀ y, f y = f x → y ≠ 0 ∧ P.ord y ≤ P.ord x := by
  have hn : x ∉ P.orderSpace (P.ord x + 1) := by rw [P.order_mem hx]; omega
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨f,fun y hy => ?_⟩
  have h : y ∉ P.orderSpace (P.ord x + 1) := by
    intro h
    apply hf
    rw [← hy,← Submodule.mem_bot k,← he]
    exact ⟨y,h,rfl⟩
  have h0 : y ≠ 0 := fun e => h (e.symm ▸ Submodule.zero_mem _)
  rw [P.order_mem h0] at h
  exact ⟨h0,by omega⟩

end BoxMoments.Poles.Place
