module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Choosing fixed sites (Lemma 8.2)

A designation picks a member of each `A`-element subset. One logarithmic-size set
of fixed sites supplies all the partners needed to realize each remaining site
as a designated member. The proof counts fibres of the map deleting the
designated member, then iterates the resulting contraction.
-/

@[expose] public section

namespace ModularHyperbolas.Anchors

open Finset

variable {α : Type*} [DecidableEq α]

/-- Every site outside the fixed set `J` and the unresolved set `R` can be
designated by adjoining it to `k` partners in `J`. -/
def Covers (mark : Finset α → α) (k : ℕ) (S J R : Finset α) : Prop :=
  ∀ i ∈ S, i ∉ J → i ∉ R → ∃ P ⊆ J, #P = k ∧ mark (insert i P) = i

/-- One greedy round with groups of size `k + 1`. The remainder shrinks by
a factor of at most `k / (k + 1)`, expressed here without division. -/
private theorem round (S : Finset α) (k : ℕ) (mark : Finset α → α)
    (hmark : ∀ T ∈ S.powersetCard (k + 1), mark T ∈ T) :
    ∃ J ⊆ S, ∃ R ⊆ S, #J ≤ k ∧ #R * (k + 1) ≤ #S * k ∧ Covers mark k S J R := by
  by_cases hsmall : #S ≤ k
  · exact ⟨S, Subset.rfl, ∅, empty_subset _, hsmall, by simp,
      fun i hi hni => (hni hi).elim⟩
  let partners (T : Finset α) := T.erase (mark T)
  have hmap : ∀ T ∈ S.powersetCard (k + 1), partners T ∈ S.powersetCard k := by
    intro T hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hsub, by
      rw [show partners T = T.erase (mark T) from rfl, card_erase_of_mem (hmark T hT), hcard]
      omega⟩
  -- Give each group weight k + 1 so the average comparison is integral.
  obtain ⟨J, hJ, hsum⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => k + 1) (b := #S - k) hmap (powersetCard_nonempty.mpr (by omega))
    (by simp only [sum_const, smul_eq_mul, card_powersetCard, Nat.choose_succ_right_eq, le_refl])
  obtain ⟨hJS, hJk⟩ := mem_powersetCard.mp hJ
  let F := (S.powersetCard (k + 1)).filter (fun T => partners T = J)
  have hF : #S - k ≤ #F * (k + 1) := by
    simpa only [sum_const, smul_eq_mul] using hsum
  have hrecover : ∀ T ∈ F, insert (mark T) J = T := by
    intro T hT
    obtain ⟨hT', hp⟩ := mem_filter.mp hT
    rw [← hp]
    exact insert_erase (hmark T hT')
  -- Distinct groups in this fibre serve distinct sites outside J.
  have hinj : Set.InjOn mark ↑F := by
    intro T hT U hU heq
    exact (hrecover T hT).symm.trans ((congrArg (fun i => insert i J) heq).trans (hrecover U hU))
  have hdis : Disjoint J (F.image mark) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hi'
    rw [← (mem_filter.mp hT).2] at hi
    exact notMem_erase _ _ hi
  have hsub : J ∪ F.image mark ⊆ S := by
    apply union_subset hJS
    intro i hi
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
    have hT' := (mem_filter.mp hT).1
    exact (mem_powersetCard.mp hT').1 (hmark T hT')
  let R := S \ (J ∪ F.image mark)
  refine ⟨J, hJS, R, sdiff_subset, hJk.le, ?_, ?_⟩
  · have hsize : #R + (k + #F) = #S := by
      have h := Nat.sub_add_cancel (card_le_card hsub)
      rw [← card_sdiff_of_subset hsub, card_union_of_disjoint hdis,
        card_image_of_injOn hinj, hJk] at h
      exact h
    have hcount : #S ≤ k + #F * (k + 1) := by omega
    nlinarith [congrArg (fun x => x * (k + 1)) hsize]
  · intro i hi hni hnr
    have himg : i ∈ F.image mark := by
      by_contra hn
      exact hnr (mem_sdiff.mpr ⟨hi, fun h => (mem_union.mp h).elim hni hn⟩)
    obtain ⟨T, hT, rfl⟩ := mem_image.mp himg
    exact ⟨J, Subset.rfl, hJk, congrArg mark (hrecover T hT)⟩

private theorem contraction {k u v : ℕ} (h : v * (k + 1) ≤ u * k) :
    (v : ℝ) ≤ u * Real.exp (-(1 / ((k : ℝ) + 1))) := by
  have hp : 0 < (k : ℝ) + 1 := by positivity
  calc
    (v : ℝ) ≤ u * (k : ℝ) / (k + 1) := (le_div_iff₀ hp).mpr (by exact_mod_cast h)
    _ = u * (1 - 1 / ((k : ℝ) + 1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (by positivity)

/-- After `n` rounds at most `k * n` sites have been fixed. -/
theorem greedy (S : Finset α) (k : ℕ) (mark : Finset α → α)
    (hmark : ∀ T ∈ S.powersetCard (k + 1), mark T ∈ T) (n : ℕ) :
    ∃ J ⊆ S, ∃ R ⊆ S, #J ≤ k * n ∧
      (#R : ℝ) ≤ #S * Real.exp (-(1 / ((k : ℝ) + 1))) ^ n ∧ Covers mark k S J R := by
  induction n with
  | zero =>
    exact ⟨∅, empty_subset _, S, Subset.rfl, by simp, by simp,
      fun _ hi _ hni => (hni hi).elim⟩
  | succ n ih =>
    obtain ⟨J, hJS, R, hRS, hJ, hR, hcovered⟩ := ih
    obtain ⟨K, hKR, U, hUR, hK, hU, hnew⟩ :=
      round R k mark (fun T hT => hmark T (powersetCard_mono hRS hT))
    refine ⟨J ∪ K, union_subset hJS (hKR.trans hRS), U, hUR.trans hRS, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le J K).trans (Nat.add_le_add hJ hK)
    · rw [pow_succ, ← mul_assoc]
      exact (contraction hU).trans (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le)
    · intro i hi hni hnu
      by_cases hir : i ∈ R
      · obtain ⟨P, hPK, hP, hdesign⟩ :=
          hnew i hir (fun h => hni (mem_union_right _ h)) hnu
        exact ⟨P, hPK.trans subset_union_right, hP, hdesign⟩
      · obtain ⟨P, hPJ, hP, hdesign⟩ :=
          hcovered i hi (fun h => hni (mem_union_left _ h)) hir
        exact ⟨P, hPJ.trans subset_union_left, hP, hdesign⟩

private theorem decay {r A n : ℕ} (hr : 0 < r) (hA : 0 < A)
    (hn : (A : ℝ) * Real.log r < n) :
    (r : ℝ) * Real.exp (-(1 / (A : ℝ))) ^ n < 1 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hlog : Real.log r < (n : ℝ) / A := by
    rw [lt_div_iff₀ hA', mul_comm]
    exact hn
  rw [← Real.exp_natCast_mul, mul_neg, ← mul_div_assoc, mul_one]
  calc
    _ < (r : ℝ) * Real.exp (-Real.log r) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hlog)) hr'
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hr', mul_inv_cancel₀ hr'.ne']

/-- Lemma 8.2. The fixed set `J` has size at most
`(A - 1) * (⌈A * log r⌉ + 1)`, where `r = #S`. We use one more greedy round
to empty the remainder, saving one block in the paper's bound. In particular
`J` is empty for `A = 1`. Only the values of `mark` on the `A`-subsets matter. -/
theorem choosing_fixed_sites (S : Finset α) (A : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    (mark : Finset α → α) (hmark : ∀ T ∈ S.powersetCard A, mark T ∈ T) :
    ∃ J ⊆ S, #J ≤ (A - 1) * (⌈(A : ℝ) * Real.log #S⌉₊ + 1) ∧
      ∀ i ∈ S, i ∉ J → ∃ P ⊆ J, #P = A - 1 ∧ mark (insert i P) = i := by
  let n := ⌈(A : ℝ) * Real.log #S⌉₊ + 1
  have hn : (A : ℝ) * Real.log #S < n := by
    dsimp [n]
    rw [Nat.cast_add_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hA' : A - 1 + 1 = A := Nat.sub_add_cancel hA
  obtain ⟨J, hJS, R, _, hJ, hR, hcover⟩ :=
    greedy S (A - 1) mark (by rwa [hA']) n
  rw [← Nat.cast_add_one, hA'] at hR
  have hlt : (#R : ℝ) < 1 :=
    hR.trans_lt (decay (r := #S) (hA.trans hr) hA hn)
  have hzero : #R < 1 := by exact_mod_cast hlt
  refine ⟨J, hJS, hJ, fun i hi hni => hcover i hi hni ?_⟩
  exact fun h => (Nat.not_lt_of_ge (card_pos.mpr ⟨i, h⟩)) hzero

/-- A relational version for applications where several sites can attain the
desired score. Each group need only admit one suitable site. -/
theorem choosing_fixed_sites_of_exists (S : Finset α) (A : ℕ) (hA : 1 ≤ A) (hr : A ≤ #S)
    (good : Finset α → α → Prop)
    (hgood : ∀ T ∈ S.powersetCard A, ∃ i ∈ T, good T i) :
    ∃ J ⊆ S, #J ≤ (A - 1) * (⌈(A : ℝ) * Real.log #S⌉₊ + 1) ∧
      ∀ i ∈ S, i ∉ J → ∃ P ⊆ J, #P = A - 1 ∧ good (insert i P) i := by
  obtain ⟨x, _⟩ := card_pos.mp (hA.trans hr)
  have hsel : ∀ T : Finset α, ∃ i, T ∈ S.powersetCard A → i ∈ T ∧ good T i := by
    intro T
    by_cases hT : T ∈ S.powersetCard A
    · obtain ⟨i, hi, hg⟩ := hgood T hT
      exact ⟨i, fun _ => ⟨hi, hg⟩⟩
    · exact ⟨x, fun h => (hT h).elim⟩
  choose mark hm using hsel
  obtain ⟨J, hJS, hsize, hj⟩ :=
    choosing_fixed_sites S A hA hr mark (fun T hT => (hm T hT).1)
  refine ⟨J, hJS, hsize, ?_⟩
  intro i hi hni
  obtain ⟨P, hPJ, hP, hmi⟩ := hj i hi hni
  have hiP : i ∉ P := fun h => hni (hPJ h)
  have hgrp : insert i P ∈ S.powersetCard A :=
    mem_powersetCard.mpr ⟨insert_subset hi (hPJ.trans hJS), by
      rw [card_insert_of_notMem hiP, hP, Nat.sub_add_cancel hA]⟩
  exact ⟨P, hPJ, hP, by simpa only [hmi] using (hm _ hgrp).2⟩

end ModularHyperbolas.Anchors
