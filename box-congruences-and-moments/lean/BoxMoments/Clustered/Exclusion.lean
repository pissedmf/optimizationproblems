module

public import BoxMoments.Clustered.Charge

/-!
# Excluding a normalized solution of the extra linear equations

The centers can be chosen before taking any extension. The equations
evaluate finite polynomial approximations; their number depends only
on the original contact multiplicities and the path length.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Clustered

open Scaling Dimension

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {u : ι → ℝ}

structure Conditions (S : Site k F α Λ K N) where
  T : ∀ p, Table S p
  z : ∀ p, Fin (Cluster.count K (S.m p)) → k
  distinct : ∀ p, Function.Injective (z p)
  nonzero : ∀ p l, z p l ≠ 0

theorem conditions [Infinite k] (S : Site k F α Λ K N) : Nonempty (Conditions S) := by
  let a := Infinite.natEmbedding k
  have h : ∃ n : ℕ, ∀ i : ℕ, a (n+i) ≠ 0 := by
    by_cases he : ∃ j, a j = 0
    · obtain ⟨j,hj⟩ := he
      refine ⟨j+1,fun i hi => ?_⟩
      have := a.injective (hi.trans hj.symm)
      omega
    exact ⟨0,fun i hi => he ⟨_,hi⟩⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨⟨fun p => Classical.choice (table S p),fun _ i => a (n+i.val),
    fun _ _ _ he => Fin.ext (Nat.add_left_cancel (a.injective he)),fun _ i => hn i.val⟩⟩

structure Directions (D : Scale L) (S : Site k F α Λ K N) (y : Variables S.n → L)
    (u : ι → ℝ) : Prop where
  positive : ∀ i, 0 ≤ u i
  upper : ∀ i, u i ≤ 1
  budget : ∀ e : Λ, Cluster.weight e.val u ≤ 1
  bound : ∀ i j, D.high (y ⟨i,j⟩) (-u i)
  attain : ∀ i, 0 < u i → ∃ j, D.Exact (y ⟨i,j⟩) (-u i)
  norm : ∃ e : Λ, Cluster.weight e.val u = 1

theorem exclude [IsAlgClosed k] [IsAlgClosed L]
    {ρ : ℝ} (P : Cluster.Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1)
    (hd : 0 < Cluster.degree Λ) (hs : S.data.Strict Λ N ρ) (C : Conditions S)
    (hf : D.Constants f) (hx : OnLocus S.locus f ((f ∘ S.initial)+y))
    (G : Directions D S y u) (t : Fin S.s → L)
    (ht : ∀ p, D.Exact (t p) (Cluster.step ρ (S.m p)))
    (hv : ∀ p l j, ((C.T p).read f y j).eval (t p * f (C.z p l)) = 0) : False := by
  obtain ⟨e,he⟩ := G.norm
  obtain ⟨i,hi⟩ := Cluster.Data.factor hs hr hr' hd e he
  have hp := Cluster.Data.positive hs e hr'
  have hrp : 0 < Cluster.R ρ := by unfold Cluster.R; positivity
  have hui : 0 < u i := lt_of_le_of_lt (by unfold Cluster.eta Cluster.Data.heights; positivity) hi
  obtain ⟨d,hb,h⟩ := charge (y := y) C.T hf i (G.bound i) (G.attain i hui)
  obtain ⟨p,ha,ho⟩ := S.data.locate hp d hb
  obtain ⟨n,hn,hl⟩ := h p
  have hw := (C.T p).ceiling P hk hr (Nat.lt_of_sub_pos ha) hf hx G.positive G.upper G.budget
    G.bound (ht p) (C.distinct p) (C.nonzero p) (hv p) hl hn
  have hm : Cluster.step ρ (S.m p) * d p ≤ Cluster.R ρ * S.data.heights i / S.data.reduced N := by
    rw [Cluster.step,div_mul_eq_mul_div,div_le_div_iff₀ (Nat.cast_pos.mpr (S.pos p)) hp,
      mul_assoc,mul_assoc,mul_comm (S.data.heights i)]
    exact mul_le_mul_of_nonneg_left ho hrp.le
  linarith

end BoxMoments.Clustered
