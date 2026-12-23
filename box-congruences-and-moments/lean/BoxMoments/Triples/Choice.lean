module

public import BoxMoments.Triples.Loss

/-!
# Selecting a full target with sufficient precision
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.RationalData

namespace BoxMoments.Triples

def table (m : Index → ℕ) (p : ℕ) (i : Index) := (m i).factorization p
def loss (m : Index → ℕ) := charge (univ.lcm m).primeFactors (table m)
def lossStar (m : Index → ℕ) : ℝ := √(√(paid (univ.lcm m).primeFactors (table m) : ℝ))

theorem loss_one (m : Index → ℕ) : 1 ≤ loss m :=
  charge_one (fun _ hp => Nat.prime_of_mem_primeFactors hp) _

theorem loss_le_star (m : Index → ℕ) : loss m ≤ lossStar m := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by unfold lossStar; positivity)
  rw [lossStar,fourth _ (Nat.cast_nonneg _)]
  exact charge_four (fun _ hp => Nat.prime_of_mem_primeFactors hp) _

theorem table_max (m : Index → ℕ) (hm : ∀ i, 0 < m i) (p : ℕ) (J : Finset Index) :
    J.sup (table m p) = (J.lcm m).factorization p := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [lcm_insert,sup_insert,ih]
    change _ = (Nat.lcm (m i) (J.lcm m)).factorization p
    rw [Nat.factorization_lcm (hm i).ne' (lcm_pos hm _).ne',Finsupp.sup_apply]
    rfl

theorem star_le {m : Index → ℕ} (hm : ∀ i, 0 < m i) : lossStar m ≤ ((univ.lcm m : ℕ) : ℝ) := by
  let Q := univ.lcm m
  have hq : 0 < Q := lcm_pos hm _
  have hh : paid Q.primeFactors (table m) ≤ Q := by
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hq.ne').ge
    refine prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
    exact (fee_le _).trans (table_max m hm p univ).le
  have h1 : 1 ≤ (Q:ℝ) := Nat.one_le_cast.mpr hq
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.cast_nonneg _)
  rw [lossStar,fourth _ (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr hh).trans (le_self_pow₀ h1 (by decide))

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {e : Copies} {M : ℕ}

def indices (c : Index → ZMod q) (i : Index) := addOrderOf (c i)

omit [NeZero q] in
theorem signed_indices (c : Index → ZMod q) (r : Reading) : indices (signed (sign r) c) = indices c := by
  funext i
  cases hi : sign r i <;> simp [indices,signed,hi]

omit [NeZero q] in
theorem signed_modulus (c : Index → ZMod q) (r : Reading) :
    modulus (signed (sign r) c) = modulus c := by
  funext J
  exact congrArg (fun f => J.lcm f) (signed_indices c r)

omit [NeZero q] in
theorem signed_amount (c : Index → ZMod q) (r : Reading) :
    amount (signed (sign r) c) = amount c := by
  funext J d
  rw [amount,signed_levels,amount]

def columns (c : Index → ZMod q) (e : Copies) (p : ℕ) (r : Reading) := exponent p (read c e r)

theorem spent (c : Index → ZMod q) (e : Copies) (r : Reading) :
    price q.primeFactors (levels c) (columns c e) r * amount c univ (addOrderOf (read c e r)) =
      modulus c univ := by
  rw [price,amount,← prod_mul_distrib,modulus,← joint_assembled]
  apply prod_congr rfl
  intro p _
  rw [← pow_add,deficit,highest,columns,exponent,Nat.sub_add_cancel (budget_le _ _ _)]

theorem choose_reading (hq : modulus c univ = q)
    (h : Uniform c s) (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i : ZMod q))
    (he : e ∈ equalPairs (box s) (part c univ)) (hM : (M:ℝ) * loss (indices c) ≤ q) :
    ∃ r, M ≤ 2 * amount c univ (addOrderOf (read c e r)) := by
  have hh : ∀ p ∈ q.primeFactors, Separated (levels c p) (columns c e p) (extra p) :=
    fun _ hp => separated hp h hu he
  obtain ⟨r,hr⟩ := price_choice (fun _ hp => Nat.prime_of_mem_primeFactors hp) hh
  have hL : charge q.primeFactors (levels c) = loss (indices c) := by
    rw [loss,show univ.lcm (indices c) = q from hq]
    rfl
  rw [hL] at hr
  let A := amount c univ (addOrderOf (read c e r))
  have ha : (price q.primeFactors (levels c) (columns c e) r : ℝ) * A = q := by
    exact_mod_cast (spent c e r).trans hq
  have hm : (M:ℝ) ≤ 2 * (A:ℝ) := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (loss_one (indices c)))
    rw [← ha] at hM
    exact hM.trans ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg A)).trans_eq (by ring))
  exact ⟨r,by exact_mod_cast hm⟩

end BoxMoments.Triples
