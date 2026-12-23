module

public import BoxMoments.MapSpaces.Cut
public import BoxMoments.Deformations.Recovery

/-!
# Separating regular evaluations on the constrained family

All functions on the constrained locus are read in the basis of the
fixed pole divisor. At each site the sample points need only avoid
these poles. The evaluation functions on the ambient Hom chart
separate every nonzero coefficient vector.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces

open Poles Curve Dimension Deformations

variable {k F ι α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {T : Uniformizers C} {A : Affine k}
    {P : Profile} {e f : ℕ} {H : ι → α →₀ ℕ}

structure Samples (T : Uniformizers C) (H : ι → α →₀ ℕ) (X : A.Point → ι → F) where
  q : ∀ i, Fin (degree (H i)+1) ↪ α
  avoids : ∀ i j, H i (q i j) = 0
  read : ∀ i, Readings T (fun z => X z i) (q i)

namespace Samples

variable {X : A.Point → ι → F} (S : Samples T H X) (D : Cut A P e f)
    (W : Frame C H)

def linear (i : ι) (j : Fin (degree (H i)+1)) : (Variables W.n → k) →ₗ[k] k :=
  (evaluate (H i) T (S.q i j) (S.avoids i j)).comp (W.coordinate i)

variable (b : (Fin A.m → k) → Variables W.n → k)
    (read : ∀ z : A.Point, D.Meets z → ∀ i, (W.coordinate i (b z.val)).val = X z i)

include read in
theorem regular_at (i : ι) (j : Fin (degree (H i)+1)) :
    S.linear W i j ∈ Deformations.regular D.chart.family b := by
  obtain ⟨p,hp⟩ := (S.read i).algebraic j
  refine ⟨p,fun z hz => ?_⟩
  let u : A.Point := ⟨z,hz.1⟩
  have he : atPoint C (H i) (S.q i j) (S.avoids i j) (W.coordinate i (b z)) =
      (⟨X u i,(S.read i).regular j u⟩ : localRing (C.place (S.q i j))) :=
    Subtype.ext (read u (D.meets hz) i)
  exact (hp u).trans (congrArg (Taylor.residue (T (S.q i j))) he.symm)

include S read in
theorem separate (x : Variables W.n → k) (hx : x ≠ 0) :
    ∃ f ∈ Deformations.regular D.chart.family b, f x ≠ 0 := by
  obtain ⟨i,hi⟩ := W.detects hx
  by_contra! h
  apply hi
  apply injective (H i) T (S.q i) (S.avoids i) (Nat.lt_succ_self _)
  rw [map_zero]
  exact funext fun j => h (S.linear W i j) (S.regular_at D W b read i j)

end Samples

end BoxMoments.MapSpaces
