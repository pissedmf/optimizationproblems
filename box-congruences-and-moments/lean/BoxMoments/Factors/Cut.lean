module

public import BoxMoments.Factors.Family

/-!
# Freezing one scalar coefficient of each factor at each marked place
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Factors.Family

open Poles Dimension

variable {k F ι J : Type*} [Field k] [Field F] [Algebra k F] (D : Family k F ι)
    [Fintype ι] (L : Submodule k F) (g : J → ι → F →ₗ[k] k)

def fixed : Set (Vector D.n k) :=
  {x ∈ D.solutions L | ∀ j i, g j i (D.term x i) = g j i (D.term D.initial i)}

omit [Fintype ι] in
theorem scalar (i : ι) (f : F →ₗ[k] k) :
    ∃ Q : MvPolynomial (Variables D.n) k, ∀ z : Variables D.n → k,
      eval z Q = 0 ↔ f (D.term (unpack z) i) = f (D.term D.initial i) := by
  obtain ⟨P,hP⟩ := project (D.affineTerm i) f
  exact ⟨P - C (f (D.term D.initial i)),fun z => by
    rw [map_sub,eval_C,hP,D.eval_term,sub_eq_zero]⟩

theorem cut_bound [Fintype J] [IsAlgClosed k] (ha : D.initial ∈ D.solutions L)
    (hf : (D.fixed L g).Finite) :
    D.dimension L ≤ (Fintype.card ι:ℕ∞) * Fintype.card J := by
  choose Q hQ using fun z : ι × J => D.scalar z.1 (g z.2 z.1)
  have hz : pack D.initial ∈ Dimension.closure (pack '' D.solutions L) :=
    zeroLocus_vanishingIdeal_le _ (Set.mem_image_of_mem pack ha)
  have hg (z) : eval (pack D.initial) (Q z) = 0 := (hQ ..).mpr rfl
  have ht : {x ∈ Dimension.closure (pack '' D.solutions L) | ∀ z, eval x (Q z) = 0}.Finite := by
    apply (hf.image pack).subset
    rintro x ⟨hx,he⟩
    exact ⟨unpack x,⟨D.closed L x hx,fun j i => (hQ (i,j) x).mp (he _)⟩,rfl⟩
  simpa only [dimension,localDim,Fintype.card_prod,Nat.cast_mul] using Dimension.cut hz Q hg ht

end BoxMoments.Factors.Family
