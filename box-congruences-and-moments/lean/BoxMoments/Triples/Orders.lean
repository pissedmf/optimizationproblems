module

public import BoxMoments.Triples.Complement

/-!
# Local exponents of the actual subsums
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {q p : ℕ} [NeZero q] {ι : Type*}

theorem assembled {m : ℕ} (hm : m ∣ q) :
    (∏ p ∈ q.primeFactors, p^m.factorization p) = m := by
  have hm0 := Nat.pos_of_dvd_of_pos hm (NeZero.pos q)
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hm0.ne').symm
  symm
  apply prod_subset (Nat.primeFactors_mono hm (NeZero.ne q))
  intro r hr hn
  have hd : ¬r ∣ m :=
    fun h => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, h, hm0.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

theorem lcm_level (c : ι → ZMod q) (p : ℕ) (J : Finset ι) :
    (J.lcm fun i => addOrderOf (c i)).factorization p = J.sup (levels c p) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [lcm_insert]
    change (Nat.lcm (addOrderOf (c i)) (J.lcm fun j => addOrderOf (c j))).factorization p = _
    rw [Nat.factorization_lcm (addOrderOf_pos _).ne'
      (lcm_pos (fun j => addOrderOf_pos (c j)) J).ne',Finsupp.sup_apply,ih,sup_insert]
    rfl

theorem joint_assembled (c : ι → ZMod q) (J : Finset ι) :
    (∏ p ∈ q.primeFactors, p^J.sup (levels c p)) = J.lcm fun i => addOrderOf (c i) := by
  simp_rw [← lcm_level]
  exact assembled (Finset.lcm_dvd fun i _ => conductor_dvd (c i))

theorem exponent_add (p : ℕ) (x y : ZMod q) :
    exponent p (x+y) ≤ max (exponent p x) (exponent p y) := by
  have hd : addOrderOf (x+y) ∣ Nat.lcm (addOrderOf x) (addOrderOf y) := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_add,
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_left _ _),
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_lcm_right _ _),zero_add]
  have h := (Nat.factorization_le_iff_dvd (addOrderOf_pos _).ne'
    (Nat.lcm_pos (addOrderOf_pos x) (addOrderOf_pos y)).ne').mpr hd
  rw [Nat.factorization_lcm (addOrderOf_pos _).ne' (addOrderOf_pos _).ne'] at h
  exact Finsupp.le_def.mp h p

omit [NeZero q] in
theorem exponent_neg (p : ℕ) (x : ZMod q) : exponent p (-x) = exponent p x := by
  rw [exponent,addOrderOf_neg]; rfl

theorem triangle (p : ℕ) (x y : ZMod q) :
    Triangle (exponent p x) (exponent p y) (exponent p (x+y)) := by
  refine ⟨exponent_add p _ _,?_,?_⟩
  · simpa only [add_neg_cancel_right,exponent_neg] using exponent_add p (x+y) (-y)
  · simpa only [add_neg_cancel_comm,exponent_neg] using exponent_add p (x+y) (-x)

theorem projected {c : ι → ZMod q} {x : ι → ℤ} (hp : p ∈ q.primeFactors)
    (hu : ∀ i, IsUnit (x i : ZMod q)) (J : Finset ι) :
    exponent p (part (localCoeff c p) J x) = exponent p (part c J x) := by
  have h := Nat.prime_of_mem_primeFactors hp
  rw [project_part c p J x hu]
  exact (Nat.pow_right_injective h.one_lt)
    (((exponent_spec h _).2.symm).trans (component_order h _))

theorem order_le {c : ι → ZMod q} {x : ι → ℤ} (hp : p ∈ q.primeFactors)
    (hu : ∀ i, IsUnit (x i : ZMod q)) (J : Finset ι) :
    exponent p (part c J x) ≤ J.sup (levels c p) := by
  rw [← projected hp hu]
  exact part_le (Nat.prime_of_mem_primeFactors hp) (local_order c p hp)
    (fun i => component_unit p (hu i)) J

variable {c : Index → ZMod q} {x : Index → ℤ}

theorem tied_top (hp : p ∈ q.primeFactors) (hu : ∀ i, IsUnit (x i : ZMod q))
    (ht : exponent p (part c univ x) < univ.sup (levels c p)) :
    ∃ i, ∃ j, i ≠ j ∧ levels c p i = univ.sup (levels c p) ∧
      levels c p j = univ.sup (levels c p) := by
  have h := Nat.prime_of_mem_primeFactors hp
  have hk : p^exponent p (part c univ x) • part (localCoeff c p) univ x = 0 := by
    rw [project_part _ _ _ _ hu,← component_order h]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨i,_,j,_,he⟩ := tied h (local_order c p hp) (fun i => component_unit p (hu i)) hk ht
  exact ⟨i,j,he⟩

omit [NeZero q] in
theorem split_sum (c : Index → ZMod q) (k : Index) (x : Index → ℤ) :
    part c univ x = part c (others k) x + reciprocal (c k) (x k) :=
  (sum_erase_add _ _ (mem_univ k)).symm

theorem third_budget (hp : p ∈ q.primeFactors) (hu : ∀ i, IsUnit (x i : ZMod q)) (k : Index) :
    budget univ (levels c p) (exponent p (part c univ x)) ≤
      budget (others k) (levels c p) (exponent p (part c (others k) x)) +
      (levels c p k - min (exponent p (part c (others k) x)) (exponent p (part c univ x))) := by
  refine complement (order_le hp hu _) ?_ (tied_top hp hu)
  have he : levels c p k = exponent p (reciprocal (c k) (x k)) := by
    rw [levels,exponent,exponent,reciprocal_order _ (hu k)]
  rw [he,split_sum c k x]
  exact triangle p _ _

end BoxMoments.Triples
