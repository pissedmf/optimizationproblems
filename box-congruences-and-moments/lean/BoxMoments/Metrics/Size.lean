module

public import BoxMoments.Geometry.Entries

/-!
# Polynomial and projective height bounds

These estimates use the logarithm of the maximum primitive coordinate.
Clearing a common integer denominator in a rational map costs nothing
in this convention.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Metrics

open Geometry

def level (x : ℤ) := max 1 (x.natAbs : ℝ)

theorem level_one (x : ℤ) : 1 ≤ level x := le_max_left _ _
theorem level_pos (x : ℤ) : 0 < level x := zero_lt_one.trans_le (level_one x)
theorem level_ge (x : ℤ) : (x.natAbs : ℝ) ≤ level x := le_max_right _ _

theorem nonneg (x : ℤ) : 0 ≤ hInt x := Real.log_nonneg (level_one x)

theorem multiply (x y : ℤ) : hInt (x*y) ≤ hInt x + hInt y := by
  change Real.log (level (x*y)) ≤ Real.log (level x) + Real.log (level y)
  rw [← Real.log_mul (level_pos _).ne' (level_pos _).ne']
  apply Real.log_le_log (level_pos _)
  refine max_le (one_le_mul_of_one_le_of_one_le (level_one x) (level_one y)) ?_
  rw [Int.natAbs_mul,Nat.cast_mul]
  exact mul_le_mul (level_ge x) (level_ge y) (Nat.cast_nonneg _) (level_pos _).le

theorem add (x y : ℤ) : hInt (x+y) ≤ Real.log 2 + (hInt x + hInt y) := by
  change Real.log (level (x+y)) ≤ Real.log 2 + (Real.log (level x) + Real.log (level y))
  rw [← Real.log_mul (level_pos _).ne' (level_pos _).ne',
    ← Real.log_mul (by norm_num) (mul_pos (level_pos _) (level_pos _)).ne']
  apply Real.log_le_log (level_pos _)
  refine max_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (level_one x) (level_one y))) ?_
  apply (Nat.cast_le.mpr (Int.natAbs_add_le ..)).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add ((level_ge x).trans (le_mul_of_one_le_right (level_pos x).le (level_one y)))
    ((level_ge y).trans (le_mul_of_one_le_left (level_pos y).le (level_one x)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def total (z : ι → ℤ) := ∑ i, hInt (z i)

theorem total_nonneg (z : ι → ℤ) : 0 ≤ total z := sum_nonneg fun _ _ => nonneg _

theorem polynomial (P : MvPolynomial ι ℤ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, hInt (eval z P) ≤ A*(1+total z) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨hInt c,nonneg _,fun z => ?_⟩
    rw [eval_C]
    exact le_mul_of_one_le_right (nonneg _) (le_add_of_nonneg_right (total_nonneg z))
  | add P Q h g =>
    obtain ⟨a,ha,hP⟩ := h
    obtain ⟨b,hb,hQ⟩ := g
    have ht := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    refine ⟨Real.log 2+(a+b),by positivity,fun z => ?_⟩
    rw [_root_.map_add]
    apply (add _ _).trans
    linarith only [hP z,hQ z,mul_nonneg ht (total_nonneg z)]
  | mul_X P i h =>
    obtain ⟨a,ha,hP⟩ := h
    refine ⟨a+1,by positivity,fun z => ?_⟩
    rw [_root_.map_mul,eval_X]
    apply (multiply _ _).trans
    have hi : hInt (z i) ≤ total z :=
      single_le_sum (f := fun j => hInt (z j)) (fun _ _ => nonneg _) (mem_univ _)
    linarith only [hi,hP z]

def projective (v : κ → ℤ) :=
  Real.log (max 1 ((univ.sup (fun j => (v j).natAbs) /
    univ.gcd (fun j => (v j).natAbs) : ℕ) : ℝ))

theorem bound [Nonempty κ] (P : κ → MvPolynomial ι ℤ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z, projective (fun j => eval z (P j)) ≤ A*(1+total z) := by
  choose a ha hp using fun j => polynomial (P j)
  refine ⟨1+∑ j, a j,le_add_of_nonneg_right (sum_nonneg fun j _ => ha j),fun z => ?_⟩
  let v (j : κ) := (eval z (P j)).natAbs
  obtain ⟨i,hi,he⟩ := univ.exists_max_image v univ_nonempty
  have hm : univ.sup v / univ.gcd v ≤ v i :=
    (Nat.div_le_self ..).trans (Finset.sup_le fun j hj => he j hj)
  apply le_trans (b := hInt (eval z (P i)))
  · exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max le_rfl (Nat.cast_le.mpr hm))
  exact (hp i z).trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := a) (fun j _ => ha j) hi).trans (le_add_of_nonneg_left zero_le_one))
    (add_nonneg zero_le_one (total_nonneg z)))

end BoxMoments.Metrics
