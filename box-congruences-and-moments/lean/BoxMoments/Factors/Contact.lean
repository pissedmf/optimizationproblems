module

public import BoxMoments.Factors.Boundary
public import BoxMoments.Factors.Specialize
public import BoxMoments.Factors.Coefficients
public import BoxMoments.Poles.Divisor

/-!
# Multiplicative contacts in Lemma 2.1

Every point in the support occurs once with a positive multiplicity.
The coefficient divisor is evaluated directly from the polynomials.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Factors

open Poles

structure Marks {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (D : Family k F ι) (α : Type*) where
  C : Curve k F α
  s : ℕ
  q : Fin s ↪ α
  m : Fin s → ℕ
  positive : ∀ p, 0 < m p
  B : ι → α →₀ ℕ
  bounded : ∀ (x : Vector D.n k) i, C.bounded (B i) (value D.b x i)

namespace Marks

variable {k F ι α : Type*} [Field k] [Field F] [Algebra k F] {D : Family k F ι}
    (M : Marks D α)

def P (p : Fin M.s) := M.C.place (M.q p)

def conditions : Submodule k F :=
  ⨅ p, (M.P p).orderSpace ((M.P p).ord D.c + M.m p)

theorem member {x : F} :
    x ∈ M.conditions ↔ ∀ p, x ∈ (M.P p).orderSpace ((M.P p).ord D.c + M.m p) :=
  Submodule.mem_iInf _

variable [Fintype ι]

def coeffCost (p : Fin M.s) := ∑ i, (M.P p).loss (D.P i)

def residual := ∑ p, (M.m p - M.coeffCost p)

def budget := ∑ i, D.d i * Curve.degree (M.B i)

def locus : Set (Vector D.n k) :=
  {x | ∀ p, ((M.m p:ℤ):WithTop ℤ) ≤ (M.P p).v (D.c⁻¹ * (∏ i, D.term x i) - 1)}

theorem solution_eq : D.solutions M.conditions = M.locus := by
  ext x
  exact M.member.trans (forall_congr' fun p => (M.P p).normalized D.nonzero)

variable {M}

theorem order_sum (ha : D.initial ∈ D.solutions M.conditions) (p : Fin M.s) :
    (∀ i, D.term D.initial i ≠ 0) ∧
      ∑ i, (M.P p).ord (D.term D.initial i) = (M.P p).ord D.c := by
  have he := (M.P p).compare D.nonzero (M.positive p) (M.member.mp ha p)
  exact ⟨fun i => prod_ne_zero_iff.mp he.1 i (mem_univ i),
    ((M.P p).prod _ _ (prod_ne_zero_iff.mp he.1)).symm.trans he.2⟩

theorem freeze (ha : D.initial ∈ D.solutions M.conditions) :
    ∃ g : Fin M.s → ι → F →ₗ[k] k,
      ∀ (p : Fin M.s) (i : ι) (y : F), g p i y = g p i (D.term D.initial i) →
        y ≠ 0 ∧ (M.P p).ord y ≤ (M.P p).ord (D.term D.initial i) := by
  choose g hg using fun p i => (M.P p).freeze ((order_sum ha p).1 i)
  exact ⟨g,hg⟩

end Marks

end BoxMoments.Factors
