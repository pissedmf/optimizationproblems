module

public import BoxMoments.Combinatorics.Allocation
public import Mathlib.NumberTheory.Divisors

/-!
# Least common multiples and the subset scale

The formulas for D are over actual finite sets. No choice of a logarithm
or a rounding convention enters the allocation.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*}

def joint (m : ι → ℕ) (J : Finset ι) : ℝ := (J.lcm m : ℕ)

@[simp] theorem joint_empty (m : ι → ℕ) : joint m ∅ = 1 := by simp [joint]

@[simp] theorem joint_singleton (m : ι → ℕ) (i : ι) :
    joint m {i} = m i := by simp [joint]

variable {m : ι → ℕ} {H : ι → ℝ}

theorem lcm_pos (hm : ∀ i, 0 < m i) (J : Finset ι) : 0 < J.lcm m :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hm i).ne')

theorem joint_ge_one (hm : ∀ i, 0 < m i) (J : Finset ι) : 1 ≤ joint m J := by
  unfold joint
  exact_mod_cast (show 1 ≤ J.lcm m from lcm_pos hm J)

theorem joint_pos (hm : ∀ i, 0 < m i) (J : Finset ι) : 0 < joint m J :=
  zero_lt_one.trans_le (joint_ge_one hm J)

theorem joint_dvd_le {d : ℕ} (hd : 0 < d) {J : Finset ι} (h : ∀ i ∈ J, m i ∣ d) :
    joint m J ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd (lcm_dvd h))

theorem le_joint (hm : ∀ i, 0 < m i) {J : Finset ι} {i : ι} (hi : i ∈ J) :
    (m i : ℝ) ≤ joint m J := Nat.cast_le.mpr (Nat.le_of_dvd (lcm_pos hm J) (dvd_lcm hi))

theorem joint_capacity [DecidableEq ι] (hm : ∀ i, 0 < m i) : Capacity (joint m) := by
  refine ⟨joint_empty _, joint_ge_one hm, ?_⟩
  intro J K
  have h : (J ∩ K).lcm m ∣ Nat.gcd (J.lcm m) (K.lcm m) :=
    Nat.dvd_gcd (lcm_mono inter_subset_left) (lcm_mono inter_subset_right)
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lcm_pos hm J)) h
  have hu : (J ∪ K).lcm m = Nat.lcm (J.lcm m) (K.lcm m) := lcm_union
  unfold joint
  rw [hu]
  exact_mod_cast (Nat.mul_le_mul_left _ hle).trans_eq (Nat.lcm_mul_gcd (J.lcm m) (K.lcm m))

variable [Fintype ι]

/-- The loss D in (1.5). -/
def scale (H : ι → ℝ) (m : ι → ℕ) := worst H (joint m)

theorem le_scale (H : ι → ℝ) (m : ι → ℕ) (J : Finset ι) :
    vol H J / joint m J ≤ scale H m := subset_le_worst _ _ _

theorem scale_le {B : ℝ} : scale H m ≤ B ↔ ∀ J, vol H J / joint m J ≤ B := worst_le

theorem scale_ge_one (H : ι → ℝ) (m : ι → ℕ) : 1 ≤ scale H m := by
  simpa using le_scale H m ∅

theorem scale_pos (H : ι → ℝ) (m : ι → ℕ) : 0 < scale H m :=
  zero_lt_one.trans_le (scale_ge_one H m)

/-- Lemma 8.4, including the optimality direction. -/
theorem allocate_lcm [DecidableEq ι] (hH : ∀ i, 1 ≤ H i) (hm : ∀ i, 0 < m i) :
    ∃ L : ι → ℝ, Feasible H (joint m) L ∧ (∏ i, H i / L i) = scale H m := by
  obtain ⟨L, _, hf, _, h⟩ := allocate (joint_capacity hm) hH
  exact ⟨L, hf, h⟩

theorem scale_divisors {q : ℕ} (hq : 0 < q) (hH : ∀ i, 1 ≤ H i) (hm : ∀ i, m i ∣ q) :
    scale H m = q.divisors.sup' ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hq.ne'⟩⟩
      (fun d => vol H (univ.filter fun i => m i ∣ d) / (d : ℝ)) := by
  have hp : ∀ i, 0 < m i := fun i => Nat.pos_of_dvd_of_pos (hm i) hq
  apply le_antisymm
  · apply scale_le.mpr
    intro J
    have hd : J.lcm m ∈ q.divisors := Nat.mem_divisors.mpr ⟨lcm_dvd fun i _ => hm i, hq.ne'⟩
    refine le_trans ?_ (le_sup' (fun d => vol H (univ.filter fun i => m i ∣ d) / (d : ℝ)) hd)
    exact div_le_div_of_nonneg_right (vol_mono hH (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, dvd_lcm hi⟩)) (joint_pos hp J).le
  · apply (sup'_le_iff _ _).mpr
    intro d hd
    let J := univ.filter fun i => m i ∣ d
    have h : joint m J ≤ d := joint_dvd_le (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq)
      fun _ hi => (mem_filter.mp hi).2
    exact (div_le_div_of_nonneg_left (zero_le_one.trans (vol_one_le hH J))
      (joint_pos hp J) h).trans (le_scale H m J)

omit [Fintype ι] in
theorem joint_const (q : ℕ) {J : Finset ι} (hJ : J.Nonempty) :
    joint (fun _ => q) J = q := by
  have eq : J.lcm (fun _ => q) = q := Nat.dvd_antisymm (lcm_dvd fun _ _ => dvd_refl _)
    (dvd_lcm hJ.choose_spec)
  rw [joint, eq]

theorem scale_const (hH : ∀ i, 1 ≤ H i) {q : ℕ} (hq : 0 < q) :
    scale H (fun _ => q) = max 1 (vol H univ / (q : ℝ)) := by
  apply le_antisymm
  · apply scale_le.mpr
    intro J
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    · rw [joint_const _ hJ]
      exact (div_le_div_of_nonneg_right (vol_mono hH (subset_univ J)) (by positivity)).trans
        (le_max_right _ _)
  · refine max_le (scale_ge_one _ _) ?_
    refine le_trans ?_ (le_scale H (fun _ => q) univ)
    exact div_le_div_of_nonneg_left (zero_le_one.trans (vol_one_le hH _))
      (joint_pos (fun _ => hq) _) (joint_dvd_le hq (fun _ _ => dvd_refl _))

theorem scale_mono {K : ι → ℝ} (hH : ∀ i, 0 ≤ H i) (h : ∀ i, H i ≤ K i) :
    scale H m ≤ scale K m := by
  apply scale_le.mpr
  intro J
  refine le_trans ?_ (le_scale K m J)
  exact div_le_div_of_nonneg_right (prod_le_prod₀ (fun i _ => hH i) (fun i _ => h i))
    (Nat.cast_nonneg _)

theorem scale_transfer {m' : ι → ℕ} (hH : ∀ i, 0 ≤ H i)
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, 0 < m' i) {C : ℝ}
    (h : ∀ J, joint m J ≤ C * joint m' J) : scale H m' ≤ C * scale H m := by
  have hC : 0 ≤ C := zero_le_one.trans (show 1 ≤ C by simpa using h ∅)
  apply scale_le.mpr
  intro J
  have hv : 0 ≤ vol H J := prod_nonneg fun i _ => hH i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_scale H m J) hC)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (joint_pos hm' J) (joint_pos hm J)).mpr
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h J) hv

end BoxMoments
