module

public import BoxMoments.Factors.Cut

/-!
# At infinity the constant term disappears

The leading product has a pure power in every escaping block. On
the other blocks we have the original univariate evaluations.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Factors.Family

open Poles

variable {k F ι J : Type*} [Field k] [Field F] [Algebra k F] (D : Family k F ι)
    [Fintype ι] [DecidableEq ι]

def coeffs := Grid.separate D.P - (fun e => D.c * Grid.separate (fun _ : ι => (1 : Polynomial F)) e)

theorem at_empty (x : Vector D.n k) :
    Grid.top D.d D.coeffs ∅ (value D.b x) = (∏ i, D.term x i) - D.c := by
  rw [coeffs,Grid.top_sub,Grid.top_scale,Grid.top_separate D.d D.P (fun _ => le_rfl),
    Grid.top_separate D.d (fun _ : ι => (1 : Polynomial F)) (by simp)]
  simp [term]

theorem at_nonempty (x : Vector D.n k) (A : Finset ι) (hA : A.Nonempty) :
    Grid.top D.d D.coeffs A (value D.b x) = ∏ i ∈ Aᶜ, D.term x i := by
  rw [coeffs,Grid.top_sub,Grid.top_scale,Grid.top_separate D.d D.P (fun _ => le_rfl),
    Grid.top_separate D.d (fun _ : ι => (1 : Polynomial F)) (by simp)]
  obtain ⟨j,hj⟩ := hA
  have hz : (∏ i, if i ∈ A then (1 : Polynomial F).coeff (D.d i)
      else (1 : Polynomial F).eval (value D.b x i)) = 0 := by
    apply prod_eq_zero (mem_univ j)
    rw [ite_eq_left hj,Polynomial.coeff_one,ite_eq_right (show D.d j ≠ 0 from (D.positive j).ne')]
  rw [hz,mul_zero,sub_zero]
  let f i := if i ∈ A then (D.P i).coeff (D.d i) else D.term x i
  change ∏ i, f i = _
  rw [← prod_mul_prod_compl A f,prod_eq_one (fun i hi => by
    unfold f
    rw [ite_eq_left hi]
    exact (D.monic i).coeff_natDegree),one_mul]
  exact prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)

variable {L : Submodule k F} {g : J → ι → F →ₗ[k] k}
    {y : Slots D.n → k}

theorem boundary (h : Limit (D.fixed L g) y) :
    (∏ i ∈ escaping y, value D.b (num y) i ^ D.d i) *
    (∏ i ∈ (escaping y)ᶜ, D.term (affine y) i) ∈ L := by
  have hb := h.boundary D.b D.d D.coeffs ∅ (disjoint_empty_left _) L (by
    intro x hx
    rw [D.at_empty]
    exact hx.1)
  rwa [empty_union,D.at_nonempty _ _ h.escapes] at hb

omit [DecidableEq ι] in
theorem leading_ne (h : Limit (D.fixed L g) y) (i : ι) (hi : i ∈ escaping y) :
    value D.b (num y) i ≠ 0 :=
  D.independent _ i (h.nonzero (mem_escaping.mp hi))

end BoxMoments.Factors.Family
