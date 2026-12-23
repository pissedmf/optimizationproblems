module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The contact matrix in Lemma 8.1

This is the finite argument after the Gauss valuation has been expressed as a
sum over roots. The depth of a pair is its common path length. Use depth zero
for different discs and cap all depths, including infinity, above the thresholds.
Roots are indexed with multiplicity. No embedding into a space of paths is
assumed. Cutting at the finitely many distinct depths gives a direct proof of
positivity for the overlap kernel.
-/

@[expose] public section

noncomputable section

open Finset

namespace ModularHyperbolas.Contact

variable {X I R : Type*}

/-- Nonnegative finite common depths with the strong triangle inequality. -/
structure Depth (X : Type*) where
  val : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ val x y
  symm : ∀ x y, val x y = val y x
  trans : ∀ x y z, min (val x y) (val y z) ≤ val x z

variable (D : Depth X)

/-- Common depths for a family of paths stopped at individual heights. -/
def matrix (z : I → X) (β : I → ℝ) (i j : I) : ℝ :=
  min (min (β i) (β j)) (D.val (z i) (z j))

/-- Stopping paths preserves the strong triangle inequality. -/
def Depth.stopped (z : I → X) (β : I → ℝ) (hβ : ∀ i, 0 ≤ β i) : Depth I where
  val := matrix D z β
  nonneg i j := le_min (le_min (hβ i) (hβ j)) (D.nonneg _ _)
  symm i j := by rw [matrix, matrix, min_comm (β i), D.symm]
  trans i j k := by
    unfold matrix
    apply le_min
    · exact le_min (min_le_of_left_le (min_le_of_left_le (min_le_left _ _)))
        (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
    · exact (le_min (min_le_of_left_le (min_le_right _ _))
        (min_le_of_right_le (min_le_right _ _))).trans (D.trans _ _ _)

section Positivity

variable [Fintype X]

/-- Each nonempty class at a fixed level contributes a square. -/
private theorem level_nonneg (w : X → ℝ) (c : ℝ) :
    0 ≤ ∑ i, ∑ j, if c ≤ D.val i j then w i * w j else 0 := by
  classical
  let row (i : X) := univ.filter fun j => c ≤ D.val i j
  have same {i j : X} (h : c ≤ D.val i j) : row i = row j := by
    ext k
    simp only [row, mem_filter, mem_univ, true_and]
    have h' : c ≤ D.val j i := (D.symm i j) ▸ h
    exact ⟨fun h₁ => (le_min h' h₁).trans (D.trans _ _ _),
      fun h₂ => (le_min h h₂).trans (D.trans _ _ _)⟩
  have self {i : X} (hi : (row i).Nonempty) : i ∈ row i := by
    obtain ⟨j, hj⟩ := hi
    have h := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, (le_min h ((D.symm i j) ▸ h)).trans (D.trans i j i)⟩
  simp_rw [← sum_filter, ← mul_sum]
  change 0 ≤ ∑ i, w i * ∑ j ∈ row i, w j
  rw [← sum_fiberwise_of_maps_to (g := row) (t := univ.image row)
    (fun i hi => mem_image_of_mem row hi)]
  refine sum_nonneg fun s hs => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  rw [sum_congr rfl (g := fun j => w j * ∑ k ∈ row i, w k)
    (fun j hj => by rw [(mem_filter.mp hj).2]), ← sum_mul]
  rcases (row i).eq_empty_or_nonempty with h | h
  · simp [h]
  have heq : univ.filter (fun j => row j = row i) = row i := by
    ext j
    rw [mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro hji
      rw [← hji]
      exact self (hji.symm ▸ h)
    · exact fun hj => (same (mem_filter.mp hj).2).symm
  rw [heq]
  exact mul_self_nonneg _

/-- Decompose the overlap above a given depth into finitely many level cuts. -/
private theorem tail_nonneg (w : X → ℝ) (s : Finset ℝ) (b : ℝ)
    (h : ∀ i j, b < D.val i j → D.val i j ∈ s) :
    0 ≤ ∑ i, ∑ j, w i * w j * max (D.val i j - b) 0 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty =>
    have hle (i j : X) : D.val i j ≤ b := le_of_not_gt fun h₀ =>
      notMem_empty _ (h i j h₀)
    simp [max_eq_right (sub_nonpos.mpr (hle _ _))]
  | insert a s ha ih =>
    by_cases hab : a ≤ b
    · apply ih
      intro i j h₀
      exact (mem_insert.mp (h i j h₀)).resolve_left (ne_of_gt (hab.trans_lt h₀))
    have hba := lt_of_not_ge hab
    have h₁ : ∀ i j, a < D.val i j → D.val i j ∈ s := by
      intro i j h₀
      exact (mem_insert.mp (h i j (hba.trans h₀))).resolve_left (ne_of_gt h₀)
    have split (i j : X) :
        w i * w j * max (D.val i j - b) 0 =
          (a - b) * (if a ≤ D.val i j then w i * w j else 0) +
          w i * w j * max (D.val i j - a) 0 := by
      by_cases hi : b < D.val i j
      · have hge : a ≤ D.val i j := by
          rcases mem_insert.mp (h i j hi) with heq | hmem
          · exact heq.ge
          · exact (ha _ hmem).le
        rw [max_eq_left (sub_nonneg.mpr hi.le), ite_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
        ring
      · have hlt := (le_of_not_gt hi).trans_lt hba
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi)), ite_eq_right (not_le.mpr hlt),
          max_eq_right (sub_nonpos.mpr hlt.le)]
        ring
    simp_rw [split, sum_add_distrib, ← mul_sum]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba.le) (level_nonneg D w a)) (ih a h₁)

/-- The overlap kernel is positive semidefinite. -/
theorem Depth.psd (w : X → ℝ) : 0 ≤ ∑ i, ∑ j, w i * w j * D.val i j := by
  let s := (univ : Finset (X × X)).image fun p => D.val p.1 p.2
  have hh (i j : X) (_ : 0 < D.val i j) : D.val i j ∈ s :=
    mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  simpa only [sub_zero, max_eq_left (D.nonneg _ _)] using tail_nonneg D w s 0 hh

end Positivity

/-- The diagonal agrees with the stopping depth when self-contacts are high
enough. This is automatic for common depths capped above all thresholds. -/
theorem matrix_diag (z : I → X) (β : I → ℝ)
    (hdiag : ∀ i, β i ≤ D.val (z i) (z i)) (i : I) :
    matrix D z β i i = β i := by
  rw [matrix, min_self, min_eq_left (hdiag i)]

variable [Fintype R]

/-- Every positive reachable height has a first threshold, including at the
endpoint where the profile can become constant. -/
theorem exists_threshold (x : X) (r : R → X) {m : ℝ} (hm : 0 < m)
    (hh : m ≤ ∑ a, D.val x (r a)) :
    ∃ b, 0 < b ∧ b ≤ D.val x x ∧ (∑ a, min b (D.val x (r a))) = m ∧
      ∀ t < b, (∑ a, min t (D.val x (r a))) < m := by
  have hR : Nonempty R := by
    by_contra! hR
    simp at hh
    exact hm.not_ge hh
  obtain ⟨k, _, hk⟩ := univ.exists_max_image (fun a => D.val x (r a)) univ_nonempty
  let f (t : ℝ) := ∑ a, min t (D.val x (r a))
  have hf : Continuous f :=
    continuous_finsetSum _ fun _ _ => continuous_id.min continuous_const
  have h₀ : f 0 = 0 := by simp [f, min_eq_left (D.nonneg _ _)]
  have hk' : f (D.val x (r k)) = ∑ a, D.val x (r a) :=
    sum_congr rfl fun a ha => min_eq_right (hk a ha)
  have hit : m ∈ Set.Icc (f 0) (f (D.val x (r k))) := ⟨h₀.trans_le hm.le, hh.trans_eq hk'.symm⟩
  obtain ⟨b, ⟨hb₀, hbk⟩, hb⟩ :=
    intermediate_value_Icc (D.nonneg _ _) hf.continuousOn hit
  have hdiag : D.val x (r k) ≤ D.val x x := by
    simpa only [D.symm (r k) x, min_self] using D.trans x (r k) x
  have hbpos : 0 < b := hb₀.lt_of_ne fun h => hm.ne (h₀.symm.trans ((congrArg f h).trans hb))
  refine ⟨b, hbpos, hbk.trans hdiag, hb, fun t ht => ?_⟩
  rw [← hb]
  refine sum_lt_sum (fun a _ => min_le_min ht.le le_rfl) ⟨k, mem_univ _, ?_⟩
  rw [min_eq_left hbk]
  exact min_lt_of_left_lt ht

variable [Fintype I]
open Sum

/-- Completing the square in the joint mark/root form gives the rank-one
lower bound. The coefficient on every root is chosen to be `-(∑ i, w i) / E`. -/
private theorem bound_of_cross (K : Depth (I ⊕ R)) {E m : ℝ}
    (hE : 0 < E) (cross : ∀ i, ∑ a, K.val (inl i) (inr a) = m)
    (root : ∑ a, ∑ b, K.val (inr a) (inr b) ≤ E * m) (w : I → ℝ) :
    m / E * (∑ i, w i) ^ 2 ≤ ∑ i, ∑ j, w i * w j * K.val (inl i) (inl j) := by
  let c := -(∑ i, w i) / E
  have h := K.psd (Sum.elim w (fun _ => c))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at h
  have hw : ∑ i, ∑ a, w i * c * K.val (inl i) (inr a) = (∑ i, w i) * c * m := by
    simp_rw [← mul_sum, cross, ← sum_mul]
  have hw' : ∑ a, ∑ i, c * w i * K.val (inr a) (inl i) = (∑ i, w i) * c * m := by
    rw [sum_comm]
    simp_rw [K.symm (inr _) (inl _), mul_comm c (w _)]
    exact hw
  rw [hw, hw'] at h
  have hc := mul_le_mul_of_nonneg_left root (mul_self_nonneg c)
  simp only [mul_sum] at hc
  have eq : m / E * (∑ i, w i) ^ 2 = -(2 * ((∑ i, w i) * c * m) + c * c * (E * m)) := by
    unfold c
    field_simp
    ring
  rw [eq]
  linarith only [h, hc]

variable [Nonempty I] (z : I → X) (r : R → X) (β : I → ℝ) {E : ℕ} {m : ℝ}

/-- Lemma 8.1, quadratic form version. The mark `i` has reached total root
contact `m` at depth `β i`. The integer `E` bounds the number of roots, counted
with multiplicity. The weights can have either sign. -/
theorem contact_psd (hβ : ∀ i, 0 ≤ β i) (hm : 0 < m) (hE : Fintype.card R ≤ E)
    (hcut : ∀ i, ∑ a, min (β i) (D.val (z i) (r a)) = m) (w : I → ℝ) :
    m / E * (∑ i, w i) ^ 2 ≤ ∑ i, ∑ j, w i * w j * matrix D z β i j := by
  classical
  have hpos : 0 < (E : ℝ) := by
    have hp : 0 < Fintype.card R := by
      by_contra! h
      have : IsEmpty R := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      obtain ⟨i⟩ := ‹Nonempty I›
      have h₀ := hcut i
      simp at h₀
      exact hm.ne h₀
    exact_mod_cast hp.trans_le hE
  -- Follow each root only as far as the mark with largest common depth.
  have hmax (a : R) := univ.exists_max_image
    (fun i => min (β i) (D.val (z i) (r a))) univ_nonempty
  choose k _ hk using hmax
  let b (a : R) := min (β (k a)) (D.val (z (k a)) (r a))
  have nb : ∀ u : I ⊕ R, 0 ≤ Sum.elim β b u := by
    rintro (i | a)
    · exact hβ i
    · exact le_min (hβ _) (D.nonneg _ _)
  let K := D.stopped (Sum.elim z r) (Sum.elim β b) nb
  have cross (i : I) : ∑ a, K.val (inl i) (inr a) = m := by
    rw [← hcut i]
    refine sum_congr rfl fun a _ => ?_
    change min (min (β i) (b a)) (D.val (z i) (r a)) = _
    rw [min_right_comm, min_eq_left (hk a i (mem_univ _))]
  have bound (a : R) : ∑ a', K.val (inr a) (inr a') ≤ m := by
    rw [← cross (k a)]
    refine sum_le_sum fun a' _ => ?_
    change min (min (b a) (b a')) (D.val (r a) (r a')) ≤
      min (min (β (k a)) (b a')) (D.val (z (k a)) (r a'))
    have h₁ : b a ≤ β (k a) := min_le_left _ _
    have h₂ : b a ≤ D.val (z (k a)) (r a) := min_le_right _ _
    apply le_min
    · exact min_le_of_left_le (min_le_min h₁ le_rfl)
    · exact (min_le_min (min_le_of_left_le h₂) le_rfl).trans (D.trans _ _ _)
  apply bound_of_cross K hpos cross _ w
  calc
    _ ≤ ∑ _a : R, m := sum_le_sum fun a _ => bound a
    _ = (Fintype.card R : ℝ) * m := by simp
    _ ≤ (E : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) hm.le

/-- Lemma 8.1, row score. Terms for other discs are zero, and the diagonal is
listed separately. -/
theorem exists_score [DecidableEq I] (hβ : ∀ i, 0 ≤ β i) (hm : 0 < m)
    (hE : Fintype.card R ≤ E) (hcut : ∀ i, ∑ a, min (β i) (D.val (z i) (r a)) = m) :
    ∃ i, m * Fintype.card I / E ≤
      β i + ∑ j ∈ univ.erase i, min (β i) (D.val (z i) (z j)) := by
  have hsum := contact_psd D z r β hβ hm hE hcut (fun _ => 1)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  have h : (∑ _i : I, m * Fintype.card I / E) ≤ ∑ i, ∑ j, matrix D z β i j := by
    apply le_trans _ hsum
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨i, hi.trans ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact add_le_add (min_le_of_left_le (min_le_left _ _))
    (sum_le_sum fun j _ => min_le_min (min_le_left _ _) le_rfl)

/-- Finite contact lemma, starting only with a reachable sum of root depths
at each mark. The thresholds, the diagonal, the rank-one lower bound, and the
large row concern the same family of paths. -/
theorem contact [DecidableEq I] (hm : 0 < m) (hE : Fintype.card R ≤ E)
    (hh : ∀ i, m ≤ ∑ a, D.val (z i) (r a)) :
    ∃ β : I → ℝ,
      (∀ i, 0 < β i) ∧
      (∀ i, (∑ a, min (β i) (D.val (z i) (r a))) = m) ∧
      (∀ i, ∀ t < β i, (∑ a, min t (D.val (z i) (r a))) < m) ∧
      (∀ i, matrix D z β i i = β i) ∧
      (∀ w : I → ℝ, m / E * (∑ i, w i) ^ 2 ≤
        ∑ i, ∑ j, w i * w j * matrix D z β i j) ∧
      ∃ i, m * Fintype.card I / E ≤
        β i + ∑ j ∈ univ.erase i, min (β i) (D.val (z i) (z j)) := by
  choose b hb hd hc ht using fun i => exists_threshold D (z i) r hm (hh i)
  exact ⟨b, hb, hc, ht, matrix_diag D z b hd, contact_psd D z r b (fun i => (hb i).le) hm hE hc,
    exists_score D z r b (fun i => (hb i).le) hm hE hc⟩

/-- The separated case in Section 12.1. Distinct reductions make all
off-diagonal depths zero, so all-ones weights control the sum of thresholds. -/
theorem separated (hβ : ∀ i, 0 ≤ β i) (hm : 0 < m) (hE : Fintype.card R ≤ E)
    (hcut : ∀ i, ∑ a, min (β i) (D.val (z i) (r a)) = m)
    (hsep : ∀ i j, i ≠ j → D.val (z i) (z j) = 0) :
    m * (Fintype.card I : ℝ) ^ 2 / E ≤ ∑ i, β i := by
  classical
  have hsum := contact_psd D z r β hβ hm hE hcut (fun _ => 1)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [mul_div_right_comm]
  refine hsum.trans (sum_le_sum fun i _ => ?_)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact min_le_of_left_le (min_le_left _ _)
  · intro j _ hji
    rw [matrix, hsep i j (Ne.symm hji), min_eq_right (le_min (hβ i) (hβ j))]

end ModularHyperbolas.Contact
