module

public import BoxMoments.Arithmetic.Conductor

/-!
# Necessity of every subset constraint

A partial sum with indices in J belongs to a subgroup of order the
least common multiple of the corresponding orders. The entries outside
J are retained as part of a label. Cauchy's inequality on these labels
gives the lower bound without any independence assumption on residues.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι α : Type*} {q : ℕ} [NeZero q]

theorem order_dvd_iff_val {m : ℕ} (hm : m ∣ q) (u : ZMod q) :
    addOrderOf u ∣ m ↔ q / m ∣ u.val := by
  have hp : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos _)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
  have h : m * u = ((m * u.val : ℕ) : ZMod q) := by simp
  rw [h, ZMod.natCast_eq_zero_iff]
  exact ⟨fun hd => Nat.dvd_of_mul_dvd_mul_left hp (by rwa [Nat.mul_div_cancel' hm]),
    fun hd => by simpa only [Nat.mul_div_cancel' hm] using Nat.mul_dvd_mul_left m hd⟩

/-- At most m residues in Z/q have additive order dividing m. -/
theorem image_card_of_order {m : ℕ} (hm : m ∣ q) (s : Finset α) (f : α → ZMod q)
    (h : ∀ x ∈ s, addOrderOf (f x) ∣ m) : (s.image f).card ≤ m := by
  rw [← card_range m]
  refine card_image_le_labels s f _ (fun x => (f x).val / (q / m)) ?_ ?_
  · intro x _
    have hp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hm)
      (Nat.pos_of_dvd_of_pos hm (NeZero.pos _))
    rw [mem_range, Nat.div_lt_iff_lt_mul hp, Nat.mul_div_cancel' hm]
    exact ZMod.val_lt _
  · intro x hx y hy he
    apply ZMod.val_injective
    rw [← Nat.div_mul_cancel ((order_dvd_iff_val hm _).mp (h x hx)),
        ← Nat.div_mul_cancel ((order_dvd_iff_val hm _).mp (h y hy)), he]

variable [Fintype ι] [DecidableEq ι]

/-- A partial sum using precisely the indices in J. -/
def partialSum (z : ι → α → ZMod q) (J : Finset ι) (x : ι → α) :=
  ∑ i ∈ J, z i (x i)

theorem image_card_lcm (s : ι → Finset α) (z : ι → α → ZMod q) (m : ι → ℕ)
    (hm : ∀ i, m i ∣ q) (hz : ∀ i, ∀ x ∈ s i, addOrderOf (z i x) ∣ m i) (J : Finset ι) :
    ((box s).image (partialSum z J)).card ≤ J.lcm m := by
  refine image_card_of_order (lcm_dvd fun i _ => hm i) _ _ ?_
  intro x hx
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, partialSum, smul_sum]
  refine sum_eq_zero fun i hi => addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_
  exact (hz _ _ (mem_box.mp hx i)).trans (dvd_lcm hi)

omit [NeZero q] in
theorem image_card_trivial (s : ι → Finset α) (z : ι → α → ZMod q) (J : Finset ι)
    (hne : ∀ i, (s i).Nonempty) :
    ((box s).image (partialSum z J)).card ≤ ∏ i ∈ J, (s i).card := by
  choose x₀ hx₀ using hne
  let t (i : ι) := if i ∈ J then s i else {x₀ i}
  let v (x : ι → α) (i : ι) := if i ∈ J then x i else x₀ i
  have hc : (box t).card = ∏ i ∈ J, (s i).card := by
    rw [card_box]
    simp only [t, apply_ite Finset.card, card_singleton, prod_ite_mem, univ_inter]
  rw [← hc]
  refine card_image_le_labels _ _ _ v ?_ ?_
  · intro x hx
    apply mem_box.mpr
    intro i
    by_cases hi : i ∈ J
    · simpa [t, v, hi] using mem_box.mp hx i
    · simp [t, v, hi]
  · intro x _ y _ he
    refine sum_congr rfl fun i hi => congrArg (z i) ?_
    simpa [v, hi] using congrFun he i

/-- The partial-sum image bound gives the sharp obstruction from J. -/
theorem image_card_subset (s : ι → Finset α) (z : ι → α → ZMod q) (m : ι → ℕ)
    (hm : ∀ i, m i ∣ q) (hz : ∀ i, ∀ x ∈ s i, addOrderOf (z i x) ∣ m i)
    (hne : ∀ i, (s i).Nonempty) (J : Finset ι) :
    ((box s).image (total z)).card ≤ J.lcm m * ∏ i ∈ Jᶜ, (s i).card := by
  let t := ((box s).image (partialSum z J)) ×ˢ ((box s).image (partialSum z Jᶜ))
  refine le_trans (b := t.card) ?_ ?_
  · refine card_image_le_labels _ _ _ (fun x => (partialSum z J x, partialSum z Jᶜ x)) ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    · intro x _ y _ he
      have e := congrArg (fun p : ZMod q × ZMod q => p.1 + p.2) he
      simpa only [partialSum, total, sum_add_sum_compl] using e
  · unfold t
    rw [card_product]
    exact Nat.mul_le_mul (image_card_lcm _ _ _ hm hz J) (image_card_trivial _ _ Jᶜ hne)

/-- Denominator-free lower bound, valid for each subset including the empty set. -/
theorem indicator_lower (s : ι → Finset α) (z : ι → α → ZMod q) (m : ι → ℕ)
    (hm : ∀ i, m i ∣ q) (hz : ∀ i, ∀ x ∈ s i, addOrderOf (z i x) ∣ m i)
    (hne : ∀ i, (s i).Nonempty) (J : Finset ι) :
    (∏ i ∈ J, ((s i).card : ℝ)) * weightMass s (fun _ _ => 1) ≤
      ((J.lcm m : ℕ) : ℝ) * mixed s z (fun _ _ => 1) := by
  have h := card_sq_le_image (box s) (total z)
  have hc := image_card_subset s z m hm hz hne J
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mass_nonneg _ _))
  rw [← mixed_ones, card_box, Nat.cast_prod, sq, Nat.cast_mul, Nat.cast_prod] at h'
  have hp : (0 : ℝ) < ∏ i ∈ Jᶜ, ((s i).card : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast (hne i).card_pos
  apply le_of_mul_le_mul_left _ hp
  simp only [weightMass, mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]
  rw [← mul_assoc, prod_compl_mul_prod, ← mul_assoc, mul_comm _ ((J.lcm m : ℕ) : ℝ)]
  exact h'

theorem reciprocal_lower (s : ι → Finset ℤ) (c : ι → ZMod q)
    (hs : ∀ i, ∀ x ∈ s i, IsUnit (x : ZMod q))
    (hne : ∀ i, (s i).Nonempty) (J : Finset ι) :
    (∏ i ∈ J, ((s i).card : ℝ)) * weightMass s (fun _ _ => 1) ≤
      ((J.lcm (fun i => addOrderOf (c i)) : ℕ) : ℝ) * mixed s (fun i => reciprocal (c i)) (fun _ _ => 1) :=
  indicator_lower s _ _ (fun _ => conductor_dvd _) (fun i x hx =>
    (reciprocal_order (c i) (hs i x hx)).dvd) hne J

end BoxMoments
