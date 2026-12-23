module

public import BoxMoments.Polynomial.Systems

/-!
# Block-multiaffine product equations

The variables are grouped by factors. A monomial can choose at most
one coordinate in each block. The output coefficients of a product
in an extension field can be projected onto any basis.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace BoxMoments.Blocks

variable {ι κ R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing S]

def window (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :=
  (Grid.rect (fun _ : ι × κ => 1)).filter (fun e => ∀ i, ∑ j, e (i,j) ≤ 1)

theorem mem_window {e : ι × κ → ℕ} :
    e ∈ window ι κ ↔ ∀ i, ∑ j, e (i,j) ≤ 1 := by
  rw [window, mem_filter]
  refine ⟨And.right, fun h => ⟨Grid.mem_rect.mpr ?_, h⟩⟩
  rintro ⟨i,j⟩
  exact (single_le_sum (f := fun k => e (i,k)) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (h i)

theorem is_window : Path.Window (window ι κ) := by
  constructor
  · intro e he f hf
    exact mem_window.mpr fun i => (sum_le_sum fun j _ => hf (i,j)).trans (mem_window.mp he i)
  · rintro ⟨i,j⟩
    rw [mem_window]
    intro k
    by_cases h : k = i
    · subst k
      simp [Pi.single_apply]
    · simp [h]

theorem fits {L : ι → ℝ} {Q : ℝ} (hl : ∀ i, 1 ≤ L i) (h : ∏ i, L i ≤ Q) :
    Path.Fits (window ι κ) (fun a => L a.1) Q := by
  intro e he
  rw [budget, Fintype.prod_prod_type]
  refine (prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => pow_nonneg
    (zero_le_one.trans (hl i)) _) ?_).trans h
  intro i _
  rw [prod_pow_eq_pow_sum]
  simpa only [pow_one] using pow_le_pow_right₀ (hl i) (mem_window.mp he i)

def shape (t : ι → κ) (a : ι × κ) : ℕ := if a.2 = t a.1 then 1 else 0

theorem shape_mem (t : ι → κ) : shape t ∈ window ι κ := by
  simp [mem_window, shape]

omit [DecidableEq ι] in
theorem shape_prod (t : ι → κ) (x : ι × κ → R) :
    (∏ a, x a ^ shape t a) = ∏ i, x (i,t i) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single_of_mem (t i) (mem_univ _)]
  · simp [shape]
  · intro j _ hj
    simp [shape, hj]

/-- The coefficient function for the product, with its constant target subtracted. -/
def equation (v : ι → κ → R) (c : R) : Coeff (ι × κ) R :=
  fun e => (∑ t : ι → κ, if e = shape t then ∏ i, v i (t i) else 0) -
    if e = 0 then c else 0

theorem equation_value (v : ι → κ → R) (c : R) (φ : R →+* S) (x : ι × κ → S) :
    Grid.value (window ι κ) (equation v c) φ x =
      (∏ i, ∑ j, φ (v i j) * x (i,j)) - φ c := by
  have hz : (0 : ι × κ → ℕ) ∈ window ι κ := by simp [mem_window]
  rw [Fintype.prod_sum]
  simp only [Grid.value, equation, map_sub, map_sum, apply_ite φ, map_prod, map_zero,
    sub_mul, sum_sub_distrib, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, sum_ite_eq' _ 0, ite_eq_left hz]
  simp only [Pi.zero_apply, pow_zero, prod_const_one, mul_one]
  congr 1
  exact sum_congr rfl fun t _ => by
    rw [sum_ite_eq', ite_eq_left (shape_mem t), prod_mul_distrib, shape_prod]

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def project (B : Basis κ F K) (f : Coeff (ι × κ) K) (k : κ) : Coeff (ι × κ) F :=
  fun e => B.repr (f e) k

/-- Reassemble the coordinate equations under any extension of scalars. -/
theorem reassemble (B : Basis κ F K) (f : Coeff (ι × κ) K)
    (φ : K →+* S) (x : ι × κ → S) :
    ∑ k, Grid.value (window ι κ) (project B f k) (φ.comp (algebraMap F K)) x * φ (B k) =
      Grid.value (window ι κ) f φ x := by
  simp only [Grid.value, sum_mul, project, RingHom.comp_apply]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [mul_right_comm _ (∏ i, x i ^ e i) (φ _), ← map_mul, ← Algebra.smul_def]
  rw [← sum_mul, ← map_sum, B.sum_repr]

theorem project_zero (B : Basis κ F K) (f : Coeff (ι × κ) K) (x : ι × κ → F)
    (h : Grid.value (window ι κ) f (RingHom.id K) (fun i => algebraMap F K (x i)) = 0) :
    ∀ k, Grid.value (window ι κ) (project B f k) (RingHom.id F) x = 0 := by
  apply Fintype.linearIndependent_iff.mp B.linearIndependent
  rw [← reassemble B] at h
  simpa [Algebra.smul_def, Grid.value, map_sum, map_prod] using h

end BoxMoments.Blocks
