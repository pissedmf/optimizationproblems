module

public import BoxMoments.Relative.Graph

/-!
# Generators of the powered witness ideal

Choose a generator at every site, independently in each of the
prescribed factors. The resulting products generate the indicated
ideal over any commutative ring, including over the integers.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace BoxMoments.Relative.Paths

variable {R J : Type*} [CommRing R]

theorem product_span {n : ℕ} (f : Fin n → J → R) :
    Ideal.span (Set.range fun w : Fin n → J => ∏ i, f i (w i)) =
      ∏ i, Ideal.span (Set.range (f i)) := by
  induction n with
  | zero =>
    have he : Set.range (fun w : Fin 0 → J => ∏ i, f i (w i)) = {1} := by
      ext a
      simp
    rw [he,Ideal.span_singleton_one,Fin.prod_univ_zero]
    exact Ideal.one_eq_top.symm
  | succ n ih =>
    rw [Fin.prod_univ_succ,← ih (fun i => f i.succ),Ideal.span_mul_span]
    congr 1
    ext a
    constructor
    · rintro ⟨w,rfl⟩
      dsimp only
      rw [Fin.prod_univ_succ]
      exact Set.mem_mul.mpr ⟨_,⟨w 0,rfl⟩,_,⟨fun i => w i.succ,rfl⟩,rfl⟩
    rintro ⟨_,⟨j,rfl⟩,_,⟨w,rfl⟩,rfl⟩
    exact ⟨Fin.cons j w,by simp [Fin.prod_univ_succ]⟩

theorem powered_span {r : ℕ} (N : ℕ) (f : Fin r → J → R) :
    Ideal.span (Set.range fun w : Fin N → Fin r → J => ∏ t, ∏ i, f i (w t i)) =
      (∏ i, Ideal.span (Set.range (f i))) ^ N := by
  rw [product_span (fun _ : Fin N => fun w : Fin r → J => ∏ i, f i (w i))]
  simp only [product_span,prod_const,card_univ,Fintype.card_fin]

end BoxMoments.Relative.Paths
