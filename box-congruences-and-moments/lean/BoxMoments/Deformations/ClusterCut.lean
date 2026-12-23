module

public import BoxMoments.Clustered.Conclusion
public import BoxMoments.Deformations.Estimate
public import BoxMoments.Deformations.Recovery

/-!
# Clustered interpolation on a chart of maps

One polynomial projection recovers every site. The simultaneous
height bound needs finite fibres only at the initial tuple.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Deformations

open Dimension Clustered Normalization

variable {k : Type} {F α ι J : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι] [Fintype J] {Λ : Finset (ι → ℕ)} {K N e f : ℕ}
  {ρ : ℚ} {C : Profile} {S : J → Site k F α Λ K N}

theorem joint (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) (P : Cluster.Precision Λ K ρ N)
    (hs : ∀ j, (S j).data.Strict Λ N ρ) {A : Family k}
    (H : Projection A (fun j => (S j).locus) (fun j => (S j).initial)) :
    A.dimension ≤ (A.count:ℕ∞) + ↑(∑ j, expense (S j)) := by
  rw [← Fintype.card_fin A.count]
  refine simultaneous hΛ hd hk hr hr' P hs A.through A.equations A.fixed H.coord
    (fun j => congrFun H.origin j) (fun z h hz j => H.image z ⟨h,hz⟩ j) ?_
  refine (H.fibres (H.point A.origin)).subset ?_
  rintro z ⟨hz,hg,h⟩
  exact ⟨⟨hz,hg⟩,funext fun j => funext (h j)⟩

theorem cluster_cut (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) (P : Cluster.Precision Λ K ρ N)
    (hs : ∀ j, (S j).data.Strict Λ N ρ) {A : Chart k C e f} (T : Tangent A)
    (H : Recovery A.family (fun j => (S j).locus) (fun j => (S j).initial)) :
    -(e:ℝ) * C.degree + C.constant - f ≤ ∑ j, (expense (S j):ℝ) := by
  obtain ⟨B⟩ := H.project
  have ht := T.obstruction.trans (add_le_add_left (joint hΛ hd hk hr hr' P hs B) _)
  have he : T.h0 ≤ A.family.count + (∑ j, expense (S j)) + T.h1 :=
    ENat.natCast_le_natCast.mp (by simp only [Nat.cast_add]; exact ht)
  rw [← Nat.cast_sum]
  exact T.lower.trans (Nat.cast_le.mpr (by unfold Tangent.remaining; omega))

end BoxMoments.Deformations
