module

public import BoxMoments.Adelic.Lift

/-!
# One linear combination for all partial coefficient tests

The scalars can be chosen from a fixed alphabet of R consecutive
integers. Once all the other scalars are fixed, at most one choice
fails a given test. This replaces the uniform distribution on a large
ring by a finite counting argument.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {κ τ : Type*} [Fintype κ] [Fintype τ] {R p a : ℕ}

/-- A subset meeting each coordinate line at most once has density at most 1/R. -/
theorem thin_card [DecidableEq κ] (S : Finset (κ → Fin R)) (j : κ)
    (h : ∀ x ∈ S, ∀ y ∈ S, (∀ i, i ≠ j → x i = y i) → x = y) :
    R * S.card ≤ Fintype.card (κ → Fin R) := by
  classical
  have hh : ((univ : Finset (Fin R)) ×ˢ S).card ≤ (univ : Finset (κ → Fin R)).card := by
    refine card_le_card_of_injOn (fun z => Function.update z.2 j z.1)
      (fun _ _ => mem_univ _) ?_
    intro x hx y hy he
    apply Prod.ext
    · simpa using congrFun he j
    · refine h _ (mem_product.mp hx).2 _ (mem_product.mp hy).2 ?_
      intro i hi
      simpa [Function.update_of_ne hi] using congrFun he i
  simpa using hh

/-- A finite union bound, allowing a different exceptional coordinate for each test. -/
theorem half_good [DecidableEq κ] (hr : 0 < R) (hn : 2 * Fintype.card τ ≤ R)
    (P : τ → (κ → Fin R) → Prop) [∀ t, DecidablePred (P t)]
    [DecidablePred (fun v => ∀ t, P t v)]
    (h : ∀ t, ∃ j : κ, ∀ x y, ¬P t x → ¬P t y → (∀ i, i ≠ j → x i = y i) → x = y) :
    Fintype.card (κ → Fin R) ≤ 2 * (univ.filter (fun v => ∀ t, P t v)).card := by
  classical
  let bad (t : τ) := univ.filter fun v => ¬P t v
  let fails := univ.filter (fun v => ¬∀ t, P t v)
  have he : fails ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨t, ht⟩ := not_forall.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  let M := Fintype.card (κ → Fin R)
  have ht (t : τ) : R * (bad t).card ≤ M := by
    obtain ⟨j, hj⟩ := h t
    exact thin_card _ j fun x hx y hy => hj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hf : R * fails.card ≤ Fintype.card τ * M := by
    refine (Nat.mul_le_mul_left _ ((card_le_card he).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun t _ => ht t)
  have h2 : 2 * fails.card ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hf).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right M hn)
  have hh : (univ.filter (fun v => ∀ t, P t v)).card + fails.card = M :=
    (card_filter_add_card_filter_not _).trans card_univ
  change M ≤ _
  omega

/-- At a prime power the order of a difference cannot exceed the larger order. -/
theorem sub_order_le (hp : p.Prime) (x y : ZMod (p^a)) :
    addOrderOf (x-y) ≤ max (addOrderOf x) (addOrderOf y) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, _, hx⟩ := (Nat.dvd_prime_pow hp).mp (conductor_dvd x)
  obtain ⟨c, _, hy⟩ := (Nat.dvd_prime_pow hp).mp (conductor_dvd y)
  have he : max (addOrderOf x) (addOrderOf y) = p ^ max b c := by
    rw [hx, hy]
    rcases le_total b c with h | h
    · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_right hp.pos h)]
    · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_right hp.pos h)]
  rw [he]
  apply Nat.le_of_dvd (Nat.pow_pos hp.pos)
  have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (show addOrderOf x ∣ p ^ max b c by rw [hx]; exact Nat.pow_dvd_pow _ (le_max_left _ _))
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (show addOrderOf y ∣ p ^ max b c by rw [hy]; exact Nat.pow_dvd_pow _ (le_max_right _ _))
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_sub, h1, h2, sub_zero]

def expense (R p : ℕ) := if p < R then R else 1

theorem order_before_scale (hp : p.Prime) (x : ZMod (p^a)) {t : ℕ} (ht : 0 < t)
    (htR : t < R) : addOrderOf x ≤ expense R p * addOrderOf (t • x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold expense
  split_ifs with h
  · have hd : addOrderOf x ∣ t * addOrderOf (t • x) := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm, ← smul_smul, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (Nat.mul_pos ht (addOrderOf_pos _)) hd).trans
      (Nat.mul_le_mul_right _ htR.le)
  · have hc : t.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
      (fun hd => h (lt_of_le_of_lt (Nat.le_of_dvd ht hd) htR)))
    have hu := (ZMod.isUnit_iff_coprime t (p^a)).mpr (hc.pow_right a)
    rw [one_mul, nsmul_eq_mul, mul_comm, conductor_mul_unit x hu]

def linear (f : κ → ZMod (p^a)) (v : κ → Fin R) := ∑ i, (v i).val • f i

theorem line_difference (f : κ → ZMod (p^a)) (j : κ) (x y : κ → Fin R)
    (he : ∀ i, i ≠ j → x i = y i) (hle : (y j).val ≤ (x j).val) :
    linear f x - linear f y = ((x j).val - (y j).val) • f j := by
  classical
  rw [linear, linear, ← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ _)]
  · simp only [nsmul_eq_mul, Nat.cast_sub hle, sub_mul]
  exact fun i _ hi => by rw [he i hi, sub_self]

theorem at_most_one (hp : p.Prime) (f : κ → ZMod (p^a)) (j : κ) {b : ℕ}
    (hb : b ≤ addOrderOf (f j)) (x y : κ → Fin R)
    (hx : expense R p * addOrderOf (linear f x) < b)
    (hy : expense R p * addOrderOf (linear f y) < b)
    (he : ∀ i, i ≠ j → x i = y i) : x = y := by
  have ht : ∀ u v : κ → Fin R,
      expense R p * addOrderOf (linear f u) < b →
      expense R p * addOrderOf (linear f v) < b →
      (∀ i, i ≠ j → u i = v i) → ¬(v j).val < (u j).val := by
    intro u v hu hv he' hlt
    have hle := order_before_scale hp (f j) (Nat.sub_pos_of_lt hlt)
      ((Nat.sub_le _ _).trans_lt (u j).isLt)
    rw [← line_difference f j u v he' hlt.le] at hle
    have hh := (hb.trans hle).trans (Nat.mul_le_mul_left _ (sub_order_le hp _ _))
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)] at hh
    exact (not_le_of_gt (max_lt hu hv)) hh
  funext i
  by_cases hi : i = j
  · subst i
    exact Fin.ext (le_antisymm (le_of_not_gt (ht x y hx hy he))
      (le_of_not_gt (ht y x hy hx fun i h => (he i h).symm)))
  exact he i hi

/-- At least half of the scalar vectors work for all the named tests at once. -/
theorem many_combinations [DecidableEq κ] (hp : p.Prime) (hr : 0 < R) (hn : 2 * Fintype.card τ ≤ R)
    (f : τ → κ → ZMod (p^a)) (b : τ → ℕ)
    (h : ∀ t, ∃ j, b t ≤ addOrderOf (f t j)) :
    Fintype.card (κ → Fin R) ≤ 2 * (univ.filter (fun v : κ → Fin R =>
      ∀ t, b t ≤ expense R p * addOrderOf (linear (f t) v))).card := by
  apply half_good hr hn (fun t v => b t ≤ expense R p * addOrderOf (linear (f t) v))
  intro t
  obtain ⟨j, hj⟩ := h t
  exact ⟨j, fun x y hx hy => at_most_one hp (f t) j hj x y (lt_of_not_ge hx) (lt_of_not_ge hy)⟩

end BoxMoments.Adelic
