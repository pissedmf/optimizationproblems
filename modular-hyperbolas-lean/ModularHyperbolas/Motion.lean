module

public import ModularHyperbolas.Order
public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# The weighted coefficient comparison in Section 9

In the weighted Gauss norm, order at least `u` means norm at most `exp (-u)`.
Given the coefficient expansion after the exterior-basis change, we bound each
diagonal factor, each differential quotient, all tensor factors, and finally
the sum of the terms. Neither the construction of the Gauss norm nor the
geometric divisibility and change-of-basis identities are assumed to be automatic.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Order

open Finset Real

variable {α : Type*} {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem prod_bound {ι : Type*} (s : Finset ι) (f : ι → K) (u : ι → ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ exp (-u i)) :
    ‖∏ i ∈ s, f i‖ ≤ exp (-(∑ i ∈ s, u i)) := by
  rw [norm_prod, ← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) h

/-- The weighted field and the finite coefficient expansion may vary with the
chosen weights. Each term has an integral signed quotient, the common factor
`Q^k`, and one `η/B` for every moving site in each of the `k` tensor slots.
The diagonal factor is one across different discs. -/
structure Expansion (K : Type*) [NormedField K] (I : Finset α) (P : α → Finset α)
    (d : α → α → ℝ) (b : α → ℝ) (v : ℝ) (k : ℕ) where
  n : ℕ
  coeff : Fin n → K
  τ : α → K
  δ : α → α → K
  diag : α → α → K
  w : α → ℝ
  B : α → K
  η : Fin n → Fin k → α → K
  c : K
  integral : ∀ a, ‖coeff a‖ ≤ 1
  trial : ∀ i ∈ I, ‖τ i‖ ≤ exp (-b i)
  diagonal : ∀ i ∈ I, ∀ j ∈ P i,
    (diag i j = 1 ∧ d i j = 0) ∨
    (diag i j = τ i - δ i j ∧ ‖δ i j‖ ≤ exp (-d i j))
  derivative : ∀ i ∈ I, ‖B i‖ = exp (-(w i - b i))
  horizontal : ∀ a t, ∀ i ∈ I, ‖η a t i‖ ≤ exp (-w i)
  expansion : c = ∑ a, coeff a * (∏ i ∈ I, ∏ j ∈ P i, diag i j) ^ k *
    (∏ t : Fin k, ∏ i ∈ I, η a t i / B i)
  constant_term : exp (-(v + k)) ≤ ‖c‖

namespace Expansion

variable {I : Finset α} {P : α → Finset α} {d : α → α → ℝ} {b : α → ℝ}
  {v : ℝ} {k : ℕ} (e : Expansion K I P d b v k)

/-- Each prescribed diagonal gives at least its truncated contact. -/
theorem diagonal_bound {i j : α} (hi : i ∈ I) (hj : j ∈ P i) :
    ‖e.diag i j‖ ≤ exp (-min (b i) (d i j)) := by
  rcases e.diagonal i hi j hj with ⟨h, hd⟩ | ⟨h, hd⟩
  · rw [h, norm_one, hd, ← exp_zero, exp_le_exp]
    exact neg_nonneg.mpr (min_le_right _ _)
  · rw [h, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le ((e.trial i hi).trans (exp_le_exp.mpr (neg_le_neg (min_le_left _ _))))
      (hd.trans (exp_le_exp.mpr (neg_le_neg (min_le_right _ _))))

omit [IsUltrametricDist K] in
/-- A change-of-basis quotient contributes at least the trial weight. -/
theorem quotient_bound (a : Fin e.n) (t : Fin k) {i : α} (hi : i ∈ I) :
    ‖e.η a t i / e.B i‖ ≤ exp (-b i) := by
  rw [norm_div, e.derivative i hi]
  apply (div_le_div_of_nonneg_right (e.horizontal a t i hi) (exp_pos _).le).trans
  rw [← exp_sub]
  exact exp_le_exp.mpr (by linarith)

/-- Weighted coefficient comparison, before taking any limit of the weights. -/
theorem comparison (e : Expansion K I P d b v k) :
    k * (∑ i ∈ I, (b i + ∑ j ∈ P i, min (b i) (d i j))) ≤ v + k := by
  let q := ∏ i ∈ I, ∏ j ∈ P i, e.diag i j
  let u := ∑ i ∈ I, ∑ j ∈ P i, min (b i) (d i j)
  let z := ∑ i ∈ I, b i
  have hq : ‖q‖ ≤ exp (-u) := by
    unfold q u
    apply prod_bound
    intro i hi
    exact prod_bound _ _ _ (fun j hj => e.diagonal_bound hi hj)
  have ht (a : Fin e.n) :
      ‖∏ t : Fin k, ∏ i ∈ I, e.η a t i / e.B i‖ ≤ exp (-z) ^ k := by
    have h := prod_bound univ (fun t : Fin k => ∏ i ∈ I, e.η a t i / e.B i)
      (fun _ => z) (fun t _ => prod_bound I _ b (fun i hi => e.quotient_bound a t hi))
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_neg,
      exp_natCast_mul] using h
  have hc : ‖e.c‖ ≤ exp (-u) ^ k * exp (-z) ^ k := by
    rw [e.expansion]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro a _
    rw [norm_mul, norm_mul, norm_pow]
    apply mul_le_mul _ (ht a) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) (e.integral a)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hq k)
  have h := e.constant_term.trans hc
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp] at h
  rw [sum_add_distrib]
  change (k : ℝ) * (z + u) ≤ v + k
  linarith

end Expansion

/-- Geometric expansion required for every admissible set of trial weights. -/
def HasExpansions [DecidableEq α]
    (S : Finset α) (A : ℕ) (m : ℝ) (curve : Finset α → Profile α)
    (v : ℝ) (k : ℕ) : Prop :=
  ∀ J ⊆ S, ∀ P : α → Finset α, Partners S J A P →
      ∀ b : α → ℝ, (∀ i ∈ S \ J, 0 < b i ∧ b i < (curve (insert i (P i))).threshold m i) →
        ∃ (L : Type) (_ : NormedField L), IsUltrametricDist L ∧
          Nonempty (Expansion L (S \ J) P
            (fun i j => let p := curve (insert i (P i)); p.D.val (p.z i) (p.z j)) b v k)

/-- A coefficient expansion for every admissible choice of trial weights
implies the strict motion estimate. The ultrametric field can depend on
the chosen sites, partners and weights. -/
theorem strictMotion_of_expansions [DecidableEq α]
    (S : Finset α) (A : ℕ) (m : ℝ) (curve : Finset α → Profile α)
    (v : ℝ) (k : ℕ)
    (hex : HasExpansions S A m curve v k) :
    StrictMotion S A m curve v k := by
  intro J hJ P hp b hb
  obtain ⟨L, _, hu, ⟨e⟩⟩ := hex J hJ P hp b hb
  exact e.comparison

end ModularHyperbolas.Order
