module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Mean sizes for two families of product fibres

For a fixed box the mean over nonzero pair targets counts precisely
the inputs avoiding zero. For an extension field one averages also
over the independent translations of the factors. Both statements
are proved by counting finite sets, with no height hypotheses.
-/

@[expose] public section

open Finset

namespace BoxMoments.Averages

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}

def positive (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K := univ.erase 0

theorem card_positive : (positive K).card = Fintype.card K - 1 := by
  simp [positive]

def targets (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :=
  Fintype.piFinset (fun _ : Fin m => positive K)

theorem mem_targets (x : Fin m → K) : x ∈ targets K m ↔ ∀ i, x i ≠ 0 := by
  simp [targets,positive,Fintype.mem_piFinset]

theorem card_targets : (targets K m).card = (Fintype.card K-1)^m := by
  simp [targets,Fintype.card_piFinset,card_positive]

variable {A : Type*} [Fintype A]

/-- The exact numerator before dividing by the number of nonzero targets. -/
theorem pair_total (x y : A → Fin m → K) :
    (∑ t ∈ targets K m, #{a : A | (fun i => x a i * y a i) = t}) =
      #{a : A | ∀ i, x a i ≠ 0 ∧ y a i ≠ 0} := by
  rw [sum_card_fiberwise_eq_card_filter univ _ (fun a i => x a i * y a i)]
  simp only [mem_targets,ne_eq,mul_eq_zero,not_or]

abbrev Box (m H : ℕ) := Fin m → Bool → Fin H

def coord {H : ℕ} (q : ℕ) (x : Box m H) (i : Fin m) (j : Bool) : ZMod q :=
  ((x i j).val + 1 : ℕ)

variable {H q : ℕ} [Fact q.Prime]

theorem coord_ne (h : H < q) (x : Box m H) (i : Fin m) (j : Bool) :
    coord q x i j ≠ 0 := by
  rw [coord,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt (x i j).isLt h)

def pair (q : ℕ) (x : Box m H) (i : Fin m) := coord q x i false * coord q x i true

theorem pair_mean (m : ℕ) (h : H < q) :
    (∑ t ∈ targets (ZMod q) m, (#{x : Box m H | pair q x = t} : ℝ)) /
      (targets (ZMod q) m).card = (H:ℝ)^(2*m) / ((q-1:ℕ):ℝ)^m := by
  have e := pair_total (fun x : Box m H => fun i => coord q x i false)
    (fun x => fun i => coord q x i true)
  change (∑ t ∈ targets (ZMod q) m, #{x : Box m H | pair q x = t}) = _ at e
  simp [coord_ne h] at e
  rw [← Nat.cast_sum,e,card_targets,ZMod.card]
  push_cast
  rw [pow_mul]

theorem translations (z : Fin m → K) :
    #{b : Fin m → K | (∏ i, (z i + b i)) ∈ positive K} = (Fintype.card K-1)^m := by
  rw [card_filter,← card_targets]
  have e := Fintype.sum_equiv (Equiv.addLeft z)
    (fun b => if (∏ i, (z i + b i)) ∈ positive K then (1:ℕ) else 0)
    (fun b => if b ∈ targets K m then 1 else 0) (by
      intro b
      simp [mem_targets,positive,prod_ne_zero_iff])
  simpa [sum_boole] using e

theorem translated_total (x : A → Fin m → K) :
    (∑ b : Fin m → K, ∑ t ∈ positive K, #{a : A | ∏ i, (x a i + b i) = t}) =
      Fintype.card A * (Fintype.card K-1)^m := by
  simp only [sum_card_fiberwise_eq_card_filter univ (positive K),
    card_filter (fun a => (∏ i, (x a i + _)) ∈ positive K)]
  rw [sum_comm]
  simp only [← card_filter,translations,sum_const,card_univ,smul_eq_mul]

theorem translated_mean (x : A → Fin m → K) :
    (∑ b : Fin m → K, ∑ t ∈ positive K, (#{a : A | ∏ i, (x a i + b i) = t} : ℝ)) /
      ((Fintype.card (Fin m → K):ℝ) * (positive K).card) =
      Fintype.card A * (((Fintype.card K - 1 : ℕ) : ℝ) / Fintype.card K)^m /
        ((Fintype.card K - 1 : ℕ) : ℝ) := by
  simp only [← Nat.cast_sum,translated_total x,Fintype.card_fun,Fintype.card_fin,card_positive]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow,← mul_div_assoc,div_div]

end BoxMoments.Averages
