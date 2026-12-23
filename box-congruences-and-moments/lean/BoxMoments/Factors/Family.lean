module

public import BoxMoments.Poles.Boundary
public import BoxMoments.Dimension.Tests

/-!
# Separate monic factors

One common setup handles both exact identities and prescribed contacts.
The error in the product belongs to a linear subspace L of the function
field over the constants. In the exact case L is zero.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Factors

open Poles Dimension

structure Family (k F ι : Type*) [Field k] [Field F] [Algebra k F] where
  n : ι → ℕ
  b : BasisData n F
  independent : ∀ (x : Vector n k) i, x i ≠ 0 → value b x i ≠ 0
  P : ι → Polynomial F
  monic : ∀ i, (P i).Monic
  positive : ∀ i, 0 < (P i).natDegree
  c : F
  nonzero : c ≠ 0
  initial : Vector n k

namespace Family

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] (D : Family k F ι)

def d (i : ι) := (D.P i).natDegree

def term (x : Vector D.n k) (i : ι) := (D.P i).eval (value D.b x i)

def affineTerm (i : ι) : MvPolynomial (Variables D.n) F :=
  ∑ l ∈ range (D.d i + 1), C ((D.P i).coeff l) * polynomial D.b i ^ l

theorem eval_term (z : Variables D.n → k) (i : ι) :
    atPoint z (D.affineTerm i) = D.term (unpack z) i := by
  rw [term,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self (D.d i))]
  simp only [affineTerm,map_sum,map_mul,map_pow,Dimension.read]
  simp [atPoint]

variable [Fintype ι]

def solutions (L : Submodule k F) : Set (Vector D.n k) :=
  {x | (∏ i, D.term x i) - D.c ∈ L}

def dimension (L : Submodule k F) :=
  localDim (pack '' D.solutions L) (pack D.initial)

theorem closed (L : Submodule k F) (x : Variables D.n → k)
    (hx : x ∈ Dimension.closure (pack '' D.solutions L)) : unpack x ∈ D.solutions L := by
  have he (z : Variables D.n → k) :
      atPoint z ((∏ i, D.affineTerm i) - C D.c) = (∏ i, D.term (unpack z) i) - D.c := by
    rw [map_sub,map_prod]
    simp only [D.eval_term]
    simp [atPoint]
  change (∏ i, D.term (unpack x) i) - D.c ∈ L
  rw [← he]
  apply Dimension.subspace hx
  rintro _ ⟨z,hz,rfl⟩
  rw [he]
  exact hz

end Family

end BoxMoments.Factors
