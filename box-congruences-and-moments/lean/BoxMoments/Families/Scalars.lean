module

public import BoxMoments.LocalHeights.Parameters
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Expanding coefficients on extension fields

A polynomial over an arbitrary extension is a finite sum of ground
polynomials times basis vectors. This gives pointwise descent even if
the tuple under consideration has no ground coordinates.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Module

namespace BoxMoments.Families

variable {K L σ I : Type*} [Field K] [Field L] [Algebra K L]

def component (u : L →ₗ[K] K) (p : MvPolynomial σ L) :=
  ∑ d ∈ p.support, monomial d (u (p.coeff d))

theorem read_component (u : L →ₗ[K] K) (p : MvPolynomial σ L) (y : σ → K) :
    eval y (component u p) = u (eval (algebraMap K L ∘ y) p) := by
  rw [component,map_sum,eval_eq (algebraMap K L ∘ y),map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod]
  have he : ∏ i ∈ d.support, (algebraMap K L ∘ y) i ^ d i =
      algebraMap K L (∏ i ∈ d.support, y i ^ d i) := by
    simp only [Function.comp_apply,map_prod,map_pow]
  rw [he,mul_comm (p.coeff d),← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul,mul_comm]

theorem sum_basis (B : Basis I K L) (x : L) (s : Finset I)
    (h : (B.repr x).support ⊆ s) :
    ∑ i ∈ s, (B.coord i x) • B i = x := by
  have he := B.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ h (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at he
  exact he

theorem expand (B : Basis I K L) (p : MvPolynomial σ L) :
    ∃ s : Finset I, ∀ x : σ → L, eval x p =
      ∑ i ∈ s, eval₂Hom (algebraMap K L) x (component (B.coord i) p) * B i := by
  classical
  let s := p.support.biUnion (fun d => (B.repr (p.coeff d)).support)
  refine ⟨s,fun x => ?_⟩
  simp only [component,map_sum,eval₂Hom_monomial,sum_mul]
  rw [sum_comm,eval_eq]
  refine sum_congr rfl fun d hd => ?_
  have hs : (B.repr (p.coeff d)).support ⊆ s :=
    subset_biUnion_of_mem (fun d => (B.repr (p.coeff d)).support) hd
  conv_lhs => lhs; rw [← sum_basis B _ s hs]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def,Finsupp.prod,mul_right_comm]

theorem descend {Z : Set (σ → K)} {x : σ → L}
    (hx : ∀ p : MvPolynomial σ K, (∀ y ∈ Z, eval y p = 0) →
      eval₂Hom (algebraMap K L) x p = 0)
    {p : MvPolynomial σ L} (hp : eval x p ≠ 0) :
    ∃ y ∈ Z, eval (algebraMap K L ∘ y) p ≠ 0 := by
  let B := Free.chooseBasis K L
  obtain ⟨s,h⟩ := expand B p
  by_contra! hn
  apply hp
  rw [h]
  apply sum_eq_zero
  intro i _
  rw [hx (component _ p) (fun y hy => by rw [read_component,hn _ hy,map_zero]),zero_mul]

end BoxMoments.Families
