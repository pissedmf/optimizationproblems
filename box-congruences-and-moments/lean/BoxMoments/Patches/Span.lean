module

public import BoxMoments.Patches.Batch

/-!
# An integer leading coefficient controls the entire span

Use both extreme parameters as interpolation nodes. Every Lagrange
denominator contains a distance at least half the diameter, and
every other distance is at least one. This saves a subdivision of
the parameter set into intervals of monotonicity.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Patch

variable {s : Finset ℤ} {x y i a : ℤ} {d H : ℕ} {P : ℤ[X]}

theorem distances_ge_one (s : Finset ℤ) (i : ℤ) : 1 ≤ distances abs s i := by
  apply one_le_prod₀
  intro j hj
  rw [← Int.cast_sub,← Int.cast_abs]
  have h := (mem_erase.mp hj).1
  have hp : 0 < |i-j| := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  exact_mod_cast (show 1 ≤ |i-j| from by omega)

theorem distances_ge (hy : y ∈ s) (i : ℤ) : |(i:ℚ)-y| ≤ distances abs s i := by
  by_cases he : y = i
  · rw [he,sub_self,abs_zero]
    exact (distances_pos _ _ _).le
  rw [distances,← prod_erase_mul _ _ (mem_erase.mpr ⟨he,hy⟩)]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [erase_right_comm]
  exact distances_ge_one (s.erase y) i

theorem denom_span (hx : x ∈ s) (hy : y ∈ s) (i : ℤ) :
    |(x:ℚ)-y|+1 ≤ 3*distances abs s i := by
  have h := abs_sub_le (x:ℚ) i y
  rw [abs_sub_comm (x:ℚ) (i:ℚ)] at h
  linarith [distances_ge hx i, distances_ge hy i, distances_ge_one s i]

theorem span_term (hx : x ∈ s) (hy : y ∈ s) {u B : ℚ} (hu : |u| ≤ B) (i : ℤ) :
    |u / ∏ j ∈ s.erase i, ((i:ℚ)-j)| * (|(x:ℚ)-y|+1) ≤ 3*B := by
  rw [abs_div,abs_prod]
  change |u| / distances abs s i * _ ≤ _
  rw [div_mul_eq_mul_div,(div_le_iff₀ (distances_pos _ _ _))]
  calc
    _ ≤ B * (3*distances abs s i) :=
      mul_le_mul hu (denom_span hx hy _) (by positivity) ((abs_nonneg _).trans hu)
    _ = _ := by ring

theorem span_sum {R : ℚ[X]} (hx : x ∈ s) (hy : y ∈ s)
    (hd : R.natDegree < s.card) (h : ∀ i ∈ s, |R.eval (i:ℚ)| ≤ H) :
    |R.coeff (s.card-1)| * (|(x:ℚ)-y|+1) ≤ s.card*(3*(H:ℚ)) := by
  rw [Lagrange.coeff_eq_sum (v := fun i : ℤ => (i:ℚ)) Int.cast_injective.injOn
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd))]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => span_term hx hy (h i hi) i

theorem leading_span (hP : 0 < P.natDegree) (hs : P.natDegree < s.card)
    (h : ∀ i ∈ s, P.eval i ∈ interval a H) (hx : x ∈ s) (hy : y ∈ s) :
    P.leadingCoeff.natAbs * ((x-y).natAbs+1) ≤ 3*(P.natDegree+1)*H := by
  have hsub : ({x,y} : Finset ℤ) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  have hc : ({x,y} : Finset ℤ).card ≤ P.natDegree+1 :=
    (card_insert_le _ _).trans (by rw [card_singleton]; omega)
  obtain ⟨t,ht,hu,htc⟩ := exists_subsuperset_card_eq hsub hc hs
  let R := liftQ P - C (↑(P.eval x) : ℚ)
  have hd : R.natDegree < t.card := (natDegree_sub_le _ _).trans_lt
    (by rw [htc,lift_degree,natDegree_C]; omega)
  have he : ∀ i ∈ t, |R.eval (i:ℚ)| ≤ H := by
    intro i hi
    unfold R
    rw [eval_sub,eval_C,lift_eval]
    exact interval_width (h i (hu hi)) (h x hx)
  have hh := span_sum (ht (by simp : x ∈ ({x,y}:Finset ℤ))) (ht (by simp : y ∈ ({x,y}:Finset ℤ))) hd he
  unfold R at hh
  rw [htc,Nat.add_sub_cancel,coeff_sub,
    coeff_C_of_ne_zero hP.ne',sub_zero,lift_coeff,← leadingCoeff,← Int.cast_abs,
    ← Int.natCast_natAbs,← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs] at hh
  have hk : P.leadingCoeff.natAbs * ((x-y).natAbs+1) ≤ (P.natDegree+1)*(3*H) := by
    exact_mod_cast hh
  exact hk.trans_eq (by ring)

end BoxMoments.Patch
