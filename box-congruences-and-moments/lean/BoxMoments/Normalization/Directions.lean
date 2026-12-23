module

public import BoxMoments.Normalization.Products

/-!
# Recovering the normalized pole orders of all blocks
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Normalization

open Scaling Dimension Clustered

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {u : ι → ℝ}

theorem directions [DecidableEq ι] (hΛ : Path.Window Λ)
    {s : L} (hs : D.Exact s 1)
    (hb : ∀ e : Products Λ S.n, D.high (s * product y e) 0)
    (ht : ∃ e : Products Λ S.n, D.Exact (s * product y e) 0) :
    ∃ u, Directions D S y u := by
  have hh (i : ι) (j : Fin (S.n i)) : D.high (y ⟨i,j⟩) (-1) := by
    have hw := hs.cancel (hb (axisIndex hΛ ⟨i,j⟩))
    rwa [axis_product,zero_sub] at hw
  let P (i : ι) := Classical.choice (D.peak (fun j => y ⟨i,j⟩) zero_le_one (hh i))
  let b i := (P i).g
  have hm (e : Λ) : Cluster.weight e.val b ≤ 1 := by
    let r : Products Λ S.n := (e,fun i => (P i).index)
    have he : D.Exact (product y r) (-Cluster.weight e.val b) := by
      rw [Cluster.weight,← sum_neg_distrib]
      refine Scale.prod_exact fun i _ => ?_
      rw [← mul_neg]
      exact (P i).lead.pow _
    have := (hs.mul he).bound (hb r)
    linarith
  refine ⟨b,fun i => (P i).positive,fun i => (P i).bound zero_le_one (hh i),
    hm,fun i => (P i).get,fun i => (P i).attains,?_⟩
  obtain ⟨e,he⟩ := ht
  have hl : D.high (product y e) (-Cluster.weight e.1.val b) := by
    rw [Cluster.weight,← sum_neg_distrib]
    refine D.prod fun i _ => ?_
    rw [← mul_neg]
    exact D.toOrders.pow _ ((P i).lower _)
  have hw := he.bound (D.mul hs.high hl)
  exact ⟨e.1,le_antisymm (hm e.1) (by linarith)⟩

end BoxMoments.Normalization
