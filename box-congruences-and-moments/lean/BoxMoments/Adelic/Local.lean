module

public import BoxMoments.Adelic.Product
public import BoxMoments.Adelic.Record

/-!
# Local exponents and the triangular labels

Labels are stored as scaled reciprocal phases. Equality of labels is
precisely the residue congruence needed for the shifted linear factors.
The scaled equation on the later variables is also proved here.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {p a r q : ℕ} {ι : Type*}

def exponent (p : ℕ) (z : ZMod q) := (addOrderOf z).factorization p

theorem exponent_spec (hp : p.Prime) (z : ZMod (p^a)) :
    exponent p z ≤ a ∧ addOrderOf z = p ^ exponent p z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d, hd, he⟩ := (Nat.dvd_prime_pow hp).mp (conductor_dvd z)
  have e : exponent p z = d := by simp only [exponent, he, hp.factorization_pow, Finsupp.single_eq_same]
  rw [e]
  exact ⟨hd, he⟩

def part (c : ι → ZMod q) (J : Finset ι) (x : ι → ℤ) :=
  ∑ i ∈ J, reciprocal (c i) (x i)

theorem scaled_reciprocal (t : ℕ) (c : ZMod q) (x : ℤ) :
    reciprocal (t • c) x = t • reciprocal c x :=
  smul_mul_assoc _ _ _

theorem scaled_order [NeZero q] (hp : p.Prime) (z : ZMod q) {b : ℕ}
    (hz : addOrderOf z = p^b) (r : ℕ) : addOrderOf (p^r • z) = p^(b-r) := by
  rw [addOrderOf_nsmul, hz]
  rcases le_total r b with h | h
  · rw [Nat.gcd_eq_right (pow_dvd_pow _ h), Nat.pow_div h hp.pos]
  · rw [Nat.gcd_eq_left (pow_dvd_pow _ h), Nat.div_self (pow_pos hp.pos _),
      Nat.sub_eq_zero_of_le h, pow_zero]

variable {b : ι → ℕ} {c : ι → ZMod q} {J : Finset ι} {x y : ι → ℤ} {i : ι}

theorem kills_term (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : IsUnit (x i : ZMod q)) (hle : b i ≤ r) :
    p^r • reciprocal (c i) (x i) = 0 := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, reciprocal_order _ hu, ho]
  exact pow_dvd_pow p hle

theorem kills_part (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod q)) (hle : J.sup b ≤ r) :
    p^r • part c J x = 0 := by
  rw [part, smul_sum]
  exact sum_eq_zero fun i hi => kills_term ho (hu i) ((le_sup hi).trans hle)

theorem part_le {c : ι → ZMod (p^a)} (hp : p.Prime)
    (ho : ∀ i, addOrderOf (c i) = p^(b i)) (hu : ∀ i, IsUnit (x i : ZMod (p^a)))
    (J : Finset ι) : exponent p (part c J x) ≤ J.sup b := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kills_part ho hu (le_refl (J.sup b)))
  rw [(exponent_spec hp _).2] at hd
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) hd)

theorem kill_higher {z : ZMod q} {k : ℕ} (h : p^r • z = 0) (hk : r ≤ k) :
    p^k • z = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr h).trans (pow_dvd_pow p hk))

theorem tied (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod q)) (he : p^r • part c J x = 0) (hr : r < J.sup b) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ b i = J.sup b ∧ b j = J.sup b := by
  classical
  have hn : J.Nonempty := by
    by_contra! hem
    simp [hem] at hr
  obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup J hn b
  refine ⟨i, hi, ?_⟩
  by_contra! h
  have hlow : (J.erase i).sup b ≤ J.sup b - 1 := by
    refine Finset.sup_le fun j hj => ?_
    rcases mem_erase.mp hj with ⟨hne, hj⟩
    have hle : b j ≤ J.sup b := le_sup hj
    have := h j hj hne.symm hmax.symm
    omega
  have he' := kill_higher he (show r ≤ J.sup b - 1 by omega)
  have hz := kills_part ho hu hlow
  rw [part, ← sum_erase_add _ _ hi, smul_add, ← part, hz, zero_add,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, reciprocal_order _ (hu i), ho, ← hmax] at he'
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) he')
  omega

variable [LinearOrder ι]

/-- The label of one input for the chosen local subset and starting level. -/
def mark (p : ℕ) (b : ι → ℕ) (c : ι → ZMod q) (J : Finset ι) (r : ℕ) (i : ι) (u : ℤ) :=
  if i ∈ J then reciprocal (p^(level b r J i) • c i) u else 0

theorem tail_equation (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod q)) (he : p^r • part c J x = 0) (hi : i ∈ J) :
    mark p b c J r i (x i) +
      ∑ j ∈ later J i, reciprocal (p^(level b r J i) • c j) (x j) = 0 := by
  have hh := kill_higher he (show r ≤ level b r J i from le_max_left _ _)
  unfold part at hh
  rw [← partition J i, sum_union (disjoint J i), smul_add, smul_sum, smul_sum] at hh
  have heq : (∑ j ∈ through J i, p^(level b r J i) • reciprocal (c j) (x j)) =
      p^(level b r J i) • reciprocal (c i) (x i) := by
    refine sum_eq_single_of_mem i (mem_filter.mpr ⟨hi, le_rfl⟩) ?_
    intro j hj hn
    obtain ⟨hj, hle⟩ := mem_filter.mp hj
    exact kills_term ho (hu j) (level_le hj (lt_of_le_of_ne hle hn))
  rw [partition J i, heq] at hh
  simpa only [mark, ite_eq_left hi, scaled_reciprocal] using hh

theorem mark_eq (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod q)) (hv : ∀ i, IsUnit (y i : ZMod q))
    (he : p^r • part c J x = 0) (hf : p^r • part c J y = 0)
    (h : ∀ j, i < j → x j = y j) :
    mark p b c J r i (x i) = mark p b c J r i (y i) := by
  by_cases hi : i ∈ J
  · rw [add_eq_zero_iff_eq_neg.mp (tail_equation ho hu he hi),
      add_eq_zero_iff_eq_neg.mp (tail_equation ho hv hf hi)]
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j (mem_filter.mp hj).2]
  · simp [mark, hi]

theorem mark_dvd [NeZero q] (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : IsUnit (x i : ZMod q)) (hv : IsUnit (y i : ZMod q)) (hi : i ∈ J)
    (h : mark p b c J r i (x i) = mark p b c J r i (y i)) :
    (p : ℤ)^(step b r J i) ∣ x i - y i := by
  rw [mark, mark, ite_eq_left hi, ite_eq_left hi] at h
  have he := (reciprocal_eq_iff _ hv hu).mp h.symm
  rwa [scaled_order hp _ (ho i), Int.natCast_pow] at he

end BoxMoments.Adelic
