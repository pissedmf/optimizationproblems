module

public import BoxMoments.Triples.Orders

/-!
# From local budgets to an integer modulus

The modulus that fixes the remaining input is the additive order of
the coefficient multiplied by the gcd of the pair and total orders.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

abbrev Point := Index → ℤ
abbrev Shape := Finset Index → ℕ

variable {q p : ℕ} [NeZero q] {c : Index → ZMod q} {x : Point}

def orders (c : Index → ZMod q) (x : Point) : Shape :=
  fun J => addOrderOf (part c J x)

def amount (c : Index → ZMod q) (J : Finset Index) (d : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p^budget J (levels c p) (d.factorization p)

def third (c : Index → ZMod q) (k : Index) (d t : ℕ) :=
  addOrderOf (d.gcd t • c k)

omit [NeZero q] in
theorem amount_pos (c : Index → ZMod q) (J : Finset Index) (d : ℕ) : 0 < amount c J d :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem third_exp (c : Index → ZMod q) (k : Index) (p : ℕ) {d t : ℕ}
    (hd : 0 < d) (ht : 0 < t) :
    (third c k d t).factorization p = levels c p k - min (d.factorization p) (t.factorization p) := by
  rw [third,addOrderOf_nsmul,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (addOrderOf_pos _).ne' (Nat.gcd_pos_of_pos_left t hd).ne',
    Nat.factorization_gcd hd.ne' ht.ne',Finsupp.inf_apply,Finsupp.inf_apply]
  change _ - min _ (min _ _) = (addOrderOf (c k)).factorization p - _
  omega

theorem amount_split (hu : ∀ i, IsUnit (x i : ZMod q)) (k : Index) :
    amount c univ (orders c x univ) ≤
      amount c (others k) (orders c x (others k)) *
        third c k (orders c x (others k)) (orders c x univ) := by
  let d := orders c x (others k)
  let t := orders c x univ
  have h : third c k d t ∣ q := conductor_dvd _
  rw [amount,amount,← assembled h,← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  rw [← pow_add,third_exp c k p (d := d) (t := t) (addOrderOf_pos _) (addOrderOf_pos _)]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (third_budget hp hu k)

omit [NeZero q] in
theorem single_order (hu : ∀ i, IsUnit (x i : ZMod q)) (i : Index) :
    orders c x {i} = addOrderOf (c i) := by
  rw [orders,part,sum_singleton,reciprocal_order _ (hu i)]

theorem single_amount (c : Index → ZMod q) (i : Index) :
    amount c {i} (addOrderOf (c i)) = addOrderOf (c i) := by
  refine Eq.trans (prod_congr rfl fun p _ => ?_) (assembled (conductor_dvd (c i)))
  have hh := budget_self {i} (levels c p)
  rw [sup_singleton] at hh
  exact congrArg (p^·) hh

omit [NeZero q] in
theorem empty_amount (c : Index → ZMod q) (d : ℕ) : amount c ∅ d = 1 := by
  apply prod_eq_one
  intro p _
  have hh := budget_le ∅ (levels c p) (d.factorization p)
  rw [sup_empty] at hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero]

theorem budget_half (J : Finset Index) (b : Index → ℕ) (r : ℕ) :
    J.sup b ≤ budget J b r * 2 := by
  unfold budget available
  omega

theorem budget_small {J : Finset Index} {b : Index → ℕ} (ha : J.sup b ≤ 2) (r : ℕ) :
    budget J b r = J.sup b := by
  by_cases hz : 0 < J.sup b
  · have h := below_lt hz
    unfold budget available distance
    omega
  · have := budget_le J b r
    omega

end BoxMoments.Triples
