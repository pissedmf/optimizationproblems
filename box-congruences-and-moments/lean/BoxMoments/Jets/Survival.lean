module

public import BoxMoments.Jets.Table

/-!
# A positive jet survives

If every positive coefficient vanished at infinity, the relations
of weights at most K would force the limiting base vector into the
joint kernel of the evaluations. This would contradict normalization.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Jets

variable {k σ J ι : Type*} [Field k] [Fintype σ] {K : ℕ} {A : Rows k σ J ι}
    {S : Set (σ → k)} {y : Slots σ J ι K → k}

theorem base_zero (h : Boundary weight (table A K '' S) y)
    (hz : ∀ x ∈ S, ∀ p i, A p i 0 x = 0) (p : J) (i : ι) :
    A p i 0 (base y) = 0 := by
  have he := h.relations (form (A p i 0)) (by
    rintro _ ⟨x,hx,rfl⟩ t
    rw [form_scaled,hz x hx,mul_zero])
  rw [form_eq] at he
  exact he

theorem base_entry (h : Boundary weight (table A K '' S) y)
    (p : J) (i : ι) (l : Fin K) :
    A p i (l.val+1) (base y) = 0^(K-(l.val+1)) * y (.inr (p,i,l)) := by
  let P : MvPolynomial (Option (Slots σ J ι K)) k :=
    form (A p i (l.val+1)) - X none ^ (K-(l.val+1)) * X (some (.inr (p,i,l)))
  have he := h.relations P (by
    rintro _ ⟨x,hx,rfl⟩ t
    unfold P
    rw [map_sub,form_scaled,map_mul,map_pow,eval_X,eval_X,sub_eq_zero]
    change t^K * _ = t^(K-(l.val+1)) * (t^(l.val+1) * _)
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel l.isLt]
    rfl)
  unfold P at he
  rw [map_sub,form_eq,map_mul,map_pow,eval_X,eval_X,sub_eq_zero] at he
  exact he

theorem survives (h : Boundary weight (table A K '' S) y)
    (hz : ∀ x ∈ S, ∀ p i, A p i 0 x = 0) (hd : detects A K) :
    ∃ p i l, y (.inr (p,i,l)) ≠ 0 := by
  by_contra! hn
  have he : base y = 0 := by
    apply hd
    intro p i l hl
    cases l with
    | zero => exact base_zero h hz p i
    | succ l =>
      rw [base_entry h p i ⟨l,hl⟩,hn,mul_zero]
  obtain ⟨s|⟨p,i,l⟩,hu⟩ := h.unit
  · exact zero_ne_one ((congrFun he s).symm.trans hu)
  exact zero_ne_one ((hn p i l).symm.trans hu)

end BoxMoments.Jets
