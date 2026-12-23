module

public import BoxMoments.Adelic.Lift
public import BoxMoments.Polynomial.Clearing

/-!
# Disjoint-variable products for reciprocal equations

Separate the coordinates whose residues have been recorded from a later
set on which a reciprocal equation holds. The product of the shifted
linear factors with its cleared numerator gains the sum of the recorded
precisions. All evaluations are first carried out over the integers.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Adelic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of linear factors on two disjoint sets. -/
def factors (T L : Finset ι) (ρ : ι → ℤ) (i : ι) : Polynomial ℤ :=
  if i ∈ T then X - C (ρ i) else if i ∈ L then X else 1

omit [Fintype ι] in
theorem factors_deg (T L : Finset ι) (ρ : ι → ℤ) (i : ι) :
    (factors T L ρ i).natDegree ≤ 1 := by
  unfold factors
  split_ifs
  · exact (natDegree_X_sub_C _).le
  · exact natDegree_X_le
  · simp

theorem factors_value {T L : Finset ι} (hd : Disjoint T L) (ρ x : ι → ℤ) :
    Grid.top (fun _ => 1) (Grid.separate (factors T L ρ)) ∅ x =
      (∏ i ∈ L, x i) * ∏ i ∈ T, (x i - ρ i) := by
  rw [Grid.top_separate _ _ (factors_deg _ _ _), ← univ_inter L, ← univ_inter T,
    ← prod_ite_mem, ← prod_ite_mem, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · simp [factors, hi, Finset.disjoint_left.mp hd hi]
  · by_cases hj : i ∈ L <;> simp [factors, hi, hj]

theorem factors_top (T L : Finset ι) (ρ x : ι → ℤ) :
    Grid.top (fun _ => 1) (Grid.separate (factors T L ρ)) (T ∪ L) x = 1 := by
  rw [Grid.top_separate _ _ (factors_deg _ _ _)]
  refine prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [ite_eq_left (mem_union_left _ hi), factors, ite_eq_left hi, coeff_sub, coeff_X_one, coeff_C]
    simp
  · by_cases hj : i ∈ L <;> simp [factors, hi, hj]

theorem factors_omit {T L : Finset ι} (hd : Disjoint T L) (ρ x : ι → ℤ)
    {i : ι} (hi : i ∈ L) :
    Grid.top (fun _ => 1) (Grid.separate (factors T (L.erase i) ρ)) (T ∪ L) x = 0 := by
  rw [Grid.top_separate _ _ (factors_deg _ _ _)]
  exact prod_eq_zero (mem_univ i) (by simp [factors, hi, Finset.disjoint_right.mp hd hi, coeff_one])

/-- The constant term v is the already specified contribution from the current list. -/
def productTest (T L : Finset ι) (ρ c : ι → ℤ) (v : ℤ) : Coeff ι ℤ :=
  (fun e => v * Grid.separate (factors T L ρ) e) +
    ∑ i ∈ L, (fun e => c i * Grid.separate (factors T (L.erase i) ρ) e)

theorem top_add {R : Type*} [CommSemiring R] (d : ι → ℕ) (c f : Coeff ι R)
    (J : Finset ι) (x : ι → R) :
    Grid.top d (c + f) J x = Grid.top d c J x + Grid.top d f J x := by
  simp only [Grid.top, Pi.add_apply, add_mul, sum_add_distrib]

theorem productTest_top {T L : Finset ι} (hd : Disjoint T L) (ρ c x : ι → ℤ) (v : ℤ) :
    Grid.top (fun _ => 1) (productTest T L ρ c v) (T ∪ L) x = v := by
  rw [productTest, top_add, Grid.top_scale, Grid.top_sum, factors_top, mul_one, add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  rw [Grid.top_scale, factors_omit hd ρ x hi, mul_zero]

def numerator (L : Finset ι) (c x : ι → ℤ) (v : ℤ) :=
  v * (∏ i ∈ L, x i) + ∑ i ∈ L, c i * ∏ j ∈ L.erase i, x j

theorem productTest_value {T L : Finset ι} (hd : Disjoint T L) (ρ c x : ι → ℤ) (v : ℤ) :
    Grid.top (fun _ => 1) (productTest T L ρ c v) ∅ x =
      numerator L c x v * ∏ i ∈ T, (x i - ρ i) := by
  rw [productTest, top_add, Grid.top_scale, Grid.top_sum, factors_value hd,
    numerator, add_mul, mul_assoc, add_right_inj, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Grid.top_scale, factors_value (hd.mono_right (erase_subset _ _)), mul_assoc]

omit [Fintype ι] in
theorem numerator_dvd {q : ℕ} (L : Finset ι) (c x : ι → ℤ) (v : ℤ)
    (hu : ∀ i ∈ L, IsUnit (x i : ZMod q))
    (he : (v : ZMod q) + ∑ i ∈ L, reciprocal (c i : ZMod q) (x i) = 0) :
    (q : ℤ) ∣ numerator L c x v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun z => z * ∏ i ∈ L, (x i : ZMod q)) he
  simp only [add_mul, sum_mul, zero_mul] at h
  convert h using 1
  simp only [numerator, Int.cast_add, Int.cast_mul, Int.cast_prod, Int.cast_sum, add_right_inj]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase L (fun j => (x j : ZMod q)) hi, reciprocal, mul_assoc,
    ← mul_assoc (x i : ZMod q)⁻¹, ZMod.inv_mul_of_unit _ (hu i hi), one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem shifts_dvd (T : Finset ι) (ρ x : ι → ℤ) (d : ι → ℕ) (p : ℕ)
    (h : ∀ i ∈ T, (p : ℤ)^d i ∣ x i - ρ i) :
    (p : ℤ) ^ (∑ i ∈ T, d i) ∣ ∏ i ∈ T, (x i - ρ i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ h

theorem atSite_cast {q : ℕ} (d : ι → ℕ) (c : Coeff ι ℤ) (J : Finset ι) (x : ι → ℤ) :
    atSite d (fun e => (c e : ZMod q)) J x = ((Grid.top d c J x : ℤ) : ZMod q) :=
  (Grid.top_map d c J x (Int.castRingHom (ZMod q))).symm

theorem productTest_vanish {T L : Finset ι} (hd : Disjoint T L) (ρ c x : ι → ℤ) (v : ℤ)
    {p a : ℕ} (d : ι → ℕ) (hu : ∀ i ∈ L, IsUnit (x i : ZMod (p^a)))
    (he : (v : ZMod (p^a)) + ∑ i ∈ L, reciprocal (c i : ZMod (p^a)) (x i) = 0)
    (hs : ∀ i ∈ T, (p : ℤ)^d i ∣ x i - ρ i) :
    atSite (fun _ => 1) (fun e => (productTest T L ρ c v e : ZMod (p^(a + ∑ i ∈ T, d i)))) ∅ x = 0 := by
  rw [atSite_cast, productTest_value hd, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_add, Int.natCast_mul,
    Int.natCast_pow p (∑ i ∈ T, d i)]
  exact mul_dvd_mul (numerator_dvd L c x v hu he) (shifts_dvd T ρ x d p hs)

/-- A nontrivial order gains exactly S places after extending the modulus by p^S. -/
theorem gain {p a d : ℕ} (hp : p.Prime) (hd : 0 < d) (v : ℤ)
    (hv : addOrderOf (v : ZMod (p^a)) = p^d) (S : ℕ) :
    addOrderOf (v : ZMod (p^(a+S))) = p^(d+S) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
    (conductor_dvd (v : ZMod (p^(a+S))))
  have iff (m : ℕ) : p^k ∣ p^(m+S) ↔ p^d ∣ p^m := by
    rw [← hk, ← hv, addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
      nsmul_eq_mul, nsmul_eq_mul, ← Int.cast_natCast (R := ZMod (p^(a+S))),
      ← Int.cast_natCast (R := ZMod (p^a)),
      ← Int.cast_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd, pow_add, pow_add, Int.natCast_mul, Int.natCast_mul,
      mul_right_comm ((p^m : ℕ) : ℤ) _ v]
    exact Int.mul_dvd_mul_iff_right (by exact_mod_cast (pow_ne_zero S hp.ne_zero))
  have hlo : d + S ≤ k := by
    have h0 : ¬ p^k ∣ p^(d-1+S) := by
      rw [iff]
      intro h
      exact (Nat.pow_lt_pow_right hp.one_lt (show d-1 < d by omega)).not_ge
        (Nat.le_of_dvd (pow_pos hp.pos _) h)
    by_contra! h
    exact h0 (pow_dvd_pow p (by omega))
  exact hk.trans (Nat.dvd_antisymm ((iff d).mpr dvd_rfl) (pow_dvd_pow p hlo))

end BoxMoments.Adelic
