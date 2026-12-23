module

public import BoxMoments.Triples.Readings

/-!
# Averaging the precision deficits over the readings

For a double tie it suffices that one of the two depths is at most the
gap plus the dyadic error. No exact comparison of the two depths is needed.
-/

@[expose] public section

open Finset

namespace BoxMoments.Triples

variable {b : Index → ℕ} {t : Reading → ℕ} {δ : ℕ} {r : Reading} {k : Index}

theorem bad_count (h : Separated b t δ) : (bad b t δ).card ≤ forbidden b := by
  rcases (bad b t δ).eq_empty_or_nonempty with he|⟨r,hr⟩
  · simp [he]
  obtain ⟨ha,hc⟩ := active_top h hr
  unfold forbidden
  rw [ite_eq_left ha]
  have hu : (tops b).card ≤ 3 := (tops b).card_le_univ.trans (by simp)
  rcases (show (tops b).card = 2 ∨ (tops b).card = 3 by omega) with hd|hd
  · obtain ⟨k,hk⟩ := tops_pair hd
    rw [ite_eq_left hd]
    simpa [Ne.symm (mate_ne k r)] using card_le_card (bad_pair h hr hk)
  · have he := eq_univ_of_card (tops b) (by simpa using hd)
    simpa [hd] using card_le_card (bad_single h hr he)

theorem one_deficit {a d x : ℕ} (hx : x ≤ a) (hd : a ≤ 3*d) :
    a - available a d x ≤ a / 3 := by
  unfold available
  omega

theorem low_gap {a d x : ℕ} (hx : x ≤ a) (hd : 3*d ≤ a) :
    2 * (a - available a d x) ≤ a - d := by
  unfold available
  omega

theorem two_deficits {a d x y : ℕ} (hx : x ≤ a) (hy : y ≤ a)
    (hf : a - d ≤ max x y + δ) :
    (a - available a d x) + (a - available a d y) ≤ 2*a / 3 + δ := by
  rcases le_total a (3*d) with h|h
  · have := one_deficit hx h
    have := one_deficit hy h
    omega
  · have h₁ := low_gap hx h
    have h₂ := low_gap hy h
    have h₃ : a - available a d x ≤ a - x := Nat.sub_le_sub_left (le_min hx (le_max_left _ _)) _
    have h₄ : a - available a d y ≤ a - y := Nat.sub_le_sub_left (le_min hy (le_max_left _ _)) _
    omega

theorem single_fee (h : Separated b t δ) (he : tops b = univ) (r : Reading) :
    deficit b (t r) ≤ highest b / 3 := by
  have hd := distance_eq (J := univ) (b := b)
    (fun i _ => mem_tops.mp (he.symm ▸ mem_univ i))
  rw [deficit,budget,hd]
  exact one_deficit (h.le r) (by unfold highest; omega)

theorem pair_fee (h : Separated b t δ) (he : tops b = others k) (r : Reading) :
    deficit b (t r) + deficit b (t (mate k r)) ≤ 2 * highest b / 3 + δ := by
  have hk : b k < univ.sup b := lt_of_le_of_ne (le_sup (mem_univ k)) (fun h =>
    (other_mem.mp (he ▸ (mem_tops.mpr h : k ∈ tops b))) rfl)
  have hd := distance_double hk (fun i hi => mem_tops.mp (he.symm ▸ other_mem.mpr hi))
  rw [deficit,deficit,budget,budget,hd]
  apply two_deficits (h.le r) (h.le _)
  have hf := h.flip k r
  unfold highest
  omega

theorem loss_outside (S : Finset Reading) (hs : bad b t δ ⊆ S) :
    ∑ r, deficit b (t r) ≤ (∑ r ∈ S, deficit b (t r)) + (4-S.card)*δ := by
  rw [← sum_add_sum_compl S,← show Sᶜ.card = 4 - S.card from by rw [card_compl]; simp]
  apply Nat.add_le_add_left
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun r hr => le_of_not_gt fun h => mem_compl.mp hr (hs (mem_bad.mpr h))

theorem sum_fee (h : Separated b t δ) :
    ∑ r, deficit b (t r) ≤ fee b + 4*δ := by
  rcases (bad b t δ).eq_empty_or_nonempty with he|⟨r,hr⟩
  · have h0 := loss_outside (b := b) (t := t) (δ := δ) ∅ (by rw [he])
    simpa using h0.trans (by simp)
  obtain ⟨ha,hc⟩ := active_top h hr
  have hu : (tops b).card ≤ 3 := (tops b).card_le_univ.trans (by simp)
  unfold fee
  rw [ite_eq_left ha]
  rcases (show (tops b).card = 2 ∨ (tops b).card = 3 by omega) with hd|hd
  · obtain ⟨k,hk⟩ := tops_pair hd
    rw [ite_eq_left hd]
    have hm := loss_outside _ (bad_pair h hr hk)
    simp [Ne.symm (mate_ne k r)] at hm
    have hf := pair_fee h hk r
    omega
  · have he := eq_univ_of_card (tops b) (by simpa using hd)
    have hm := loss_outside _ (bad_single h hr he)
    simp at hm
    have hf := single_fee h he r
    simp only [hd, show ¬ (3:ℕ) = 2 by decide,ite_false,ite_true]
    omega

end BoxMoments.Triples
