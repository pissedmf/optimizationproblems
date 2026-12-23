module

public import BoxMoments.Widths.Combine

/-!
# One and two unit-frequency inputs
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ι : Type*} {q : ℕ} [NeZero q] {A ε : ℝ}

def scaleTerm (q : ℕ) (U S ε A : ℝ) := A * U^ε * density q U * S

omit [NeZero q] in
theorem scale_nonneg {U S : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (hA : 0 ≤ A) :
    0 ≤ scaleTerm q U S ε A :=
  mul_nonneg (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hU _)) (density_nonneg _ _)) hS

theorem scale_mono {q : ℕ} {U S B : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (hA : A ≤ B) :
    scaleTerm q U S ε A ≤ scaleTerm q U S ε B :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hU _)) (density_nonneg _ _)) hS

theorem single_cost (a : Input q) :
    (↑(a.H ⌈/⌉ q : ℕ) : ℝ) ≤ 3 * density q a.length := by
  rcases le_total a.H q with hh|hh
  · have ht : a.H ⌈/⌉ q ≤ 1 := (ceilDiv_le_iff_le_mul (NeZero.pos q)).mpr (by simpa)
    exact (Nat.cast_le_one.mpr ht).trans (one_le_mul_of_one_le_of_one_le
      (by norm_num) (density_one _ _))
  · have hx := Tiles.count_one (H := a.H) (L := (q:ℝ)) (Nat.one_le_cast.mpr (NeZero.pos q))
      (Nat.cast_le.mpr hh)
    rw [Nat.floor_natCast] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

theorem single_case (he : 0 ≤ ε) (hA : 3 ≤ A) (f : ι → Input q) (i : ι) :
    moment f {i} ≤ bound f {i} ε A := by
  let a := f i
  have ht := one_list a.sub a.c a.w
  rw [conductor_unit a.unit] at ht
  simp only [moment,bound,widths,squares,prod_singleton]
  have hh : 3 ≤ A * a.length ^ ε := hA.trans (le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow a.length_one he))
  exact ht.trans (mul_le_mul_of_nonneg_right ((single_cost a).trans
    (mul_le_mul_of_nonneg_right hh (density_nonneg _ _))) a.square_nonneg)

def TwoAt (ε A : ℝ) := ∀ (q : ℕ) [NeZero q], ∀ a b : Input q,
  (∑ u, a.value u * b.value u) / (q:ℝ) ≤
    scaleTerm q (a.length * b.length) (a.square * b.square) ε A

theorem two_at (he : 0 < ε) (h : Pairing.TwoLists) : ∃ A, 3 ≤ A ∧ TwoAt ε A := by
  obtain ⟨B,hB,hb⟩ := h ε he
  refine ⟨max 3 B,le_max_left _ _,?_⟩
  intro q inst a b
  have ht := hb q a.c b.c a.H b.H a.pos b.pos a.a b.a _ a.sub _ b.sub a.w b.w
  rw [conductor_unit a.unit,conductor_unit b.unit] at ht
  have hL := zero_le_one.trans a.length_one
  have hR := zero_le_one.trans b.length_one
  have hs : Pairing.scale₂ a.H b.H q q ≤ density q (a.length*b.length) := by
    rw [Pairing.scale₂,Nat.lcm_self]
    have h₁ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hL b.length_one)
      (Nat.cast_nonneg (α := ℝ) q)
    have h₂ := div_le_div_of_nonneg_right (le_mul_of_one_le_left hR a.length_one)
      (Nat.cast_nonneg (α := ℝ) q)
    exact max_le (max_le (le_max_left _ _) (h₁.trans (le_max_right _ _)))
      (max_le (h₂.trans (le_max_right _ _)) (le_max_right _ _))
  simp only [Pairing.moment,meanSq,norm_mul,mul_pow] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ hs (by unfold Pairing.scale₂; positivity)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hL hR) _)))
    (mul_nonneg a.square_nonneg b.square_nonneg))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (mul_nonneg hL hR) ε)

theorem small_case [DecidableEq ι] (he : 0 ≤ ε) (hA : 3 ≤ A) (h : TwoAt ε A)
    (f : ι → Input q) (J : Finset ι) (hj : J.Nonempty) (hc : J.card ≤ 2) :
    moment f J ≤ bound f J ε A := by
  rcases lt_or_eq_of_le hc with hl|hl
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (Nat.le_of_lt_succ hl) (card_pos.mpr hj))
    exact single_case he hA _ _
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hl
  simp only [moment,bound,widths,squares,prod_insert (by simp [hij] : i ∉ ({j} : Finset ι)),
    prod_singleton]
  exact h q (f i) (f j)

omit [NeZero q] in
theorem small_proper [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι ≤ 3)
    (he : 0 ≤ ε) (hA : 3 ≤ A) (h : TwoAt ε A) (f : ι → Input q) : Proper f ε A := by
  intro J hj hne r inst hr
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ J,hne⟩)
  rw [card_univ] at hc
  exact small_case he hA h _ _ hj (by omega)

end BoxMoments.Widths
