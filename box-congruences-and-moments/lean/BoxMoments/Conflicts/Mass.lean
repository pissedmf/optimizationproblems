module

public import BoxMoments.Conflicts.Transfer

/-!
# Summing the four possible choices at the selected edge
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Conflicts

open Finset Triples Adelic Cycles RationalData Reductions

variable {q G k : ℕ} [NeZero q] {D : Layout} {N : Powers} {c : Index → ZMod q}
  {F : Finset Copies} {s : Index → Finset ℤ} {H : Index → ℕ} {z : Index → ℤ} {K : ℝ}

theorem four (F : Finset Copies) (w : Index → ℤ → ℂ) {B : ℝ}
    {P : Copies → Reading → Prop} (ht : ∀ e ∈ F, ∃ t, P e t)
    (hb : ∀ t : Reading, ∀ E ⊆ F, (∀ e ∈ E, P e t) → cross (E.image (exchange t))
      (tensor w) (tensor w) ≤ B) : cross F (tensor w) (tensor w) ≤ 4 * B := by
  choose! f hf using ht
  rw [cross,← sum_fiberwise F f]
  have hc : (4:ℝ)*B = ∑ _ : Reading, B := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num
  rw [hc]
  apply sum_le_sum
  intro t _
  change cross (fibre F f t) (tensor w) (tensor w) ≤ B
  rw [← exchange_weight t]
  apply hb t _ (filter_subset _ _)
  intro e he
  obtain ⟨hm,hl⟩ := mem_filter.mp he
  rw [← hl]
  exact hf _ hm

theorem transfer (hm : N.Orders D (indices c)) (hq : q = N.Q) (ho : N.Odd)
    (u : Mark N.a) (v : Mark N.b) (w : Mark N.d)
    (hh : Supply G k H K) (hn : q ≤ G^k)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (he : F ⊆ equalPairs (box s) (part c univ))
    (ht : ∀ e ∈ F, ∃ t, Selected N D c e u.val v.val w.val t)
    (ha : ∀ t, ∃ A : Periods.Triple → Prop, D.Allowed ((hm.signed t).grid hq ho u v w) H G A ∧
      ∀ e ∈ F, Selected N D c e u.val v.val w.val t → A (Grid.diagonal (read c e t)))
    (V : Index → ℤ → ℂ) :
    cross F (tensor V) (tensor V) ≤ 4 * (K^2 * weightMass s V) := by
  apply four F V ht
  intro t E hE hsel
  obtain ⟨A,hab,hA⟩ := ha t
  have hw : ∀ J, size H J ≤ modulus (signed (sign t) c) J := by rwa [signed_modulus]
  refine Layout.combine hab hh hs hw ((hm.signed t).live hq ho u v w)
    (((hm.signed t).size hq ho u v w).trans hn) ?_ ?_ V
  · intro e hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact exchange_collision t (he (hE hb))
  intro e hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact (hsel b hb).matched hm hq ho u v w (on_units hs) (he (hE hb))
    (hA b (hE hb) (hsel b hb))

end BoxMoments.Conflicts
