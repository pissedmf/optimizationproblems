module

public import BoxMoments.Poles.Motion
public import BoxMoments.Dimension.Linear

/-!
# Lemma 2.2 with Krull local dimension

For any finite-dimensional pole spaces satisfying the stated function
field and degree conditions, the actual local dimension of the contact
locus is at most the square of the number of variables. The proof does
not take a curve of solutions or a specialization principle as input.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Poles.Problem

open Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (D : Problem k F α d)

def equation : MvPolynomial (Variables D.n) F :=
  Grid.top d (MvPolynomial.C ∘ D.c) ∅ (polynomial D.b)

theorem evaluates (x : Variables D.n → k) :
    atPoint x D.equation = D.eval ∅ (unpack x) := by
  rw [equation,Grid.top_map]
  have he : atPoint x ∘ (MvPolynomial.C ∘ D.c) = D.c := by funext e; simp [atPoint]
  have hh : atPoint x ∘ polynomial D.b = value D.b (unpack x) := funext (read _ x)
  change Grid.top d (atPoint x ∘ (MvPolynomial.C ∘ D.c)) ∅ (atPoint x ∘ polynomial D.b) = _
  rw [he,hh]
  rfl

theorem closed (x : Variables D.n → k) (hx : x ∈ Dimension.closure (pack '' D.solutions)) :
    unpack x ∈ D.solutions := by
  intro p
  rw [← D.evaluates]
  apply Dimension.subspace hx
  rintro _ ⟨z,hz,rfl⟩
  rw [D.evaluates]
  exact hz p

def dimension := localDim (pack '' D.solutions) (pack D.initial)

variable [IsAlgClosed k]

theorem motion_of_large (ha : D.initial ∈ D.solutions)
    (hl : (Fintype.card ι:ℕ∞)^2 < D.dimension) : Nonempty (D.data.Motion d) := by
  apply D.motion
  intro w hs
  apply hl.not_ge
  rw [sq]
  exact slice_bound ha D.closed hs

theorem successive (ha : D.initial ∈ D.solutions)
    (h : ∀ J : Finset ι, J.Nonempty → D.data.cost d J < D.data.degree J) :
    D.dimension ≤ (Fintype.card ι:ℕ∞)^2 := by
  obtain ⟨_,hf⟩ := D.finite_slice h
  rw [sq]
  exact slice_bound ha D.closed hf

end BoxMoments.Poles.Problem
