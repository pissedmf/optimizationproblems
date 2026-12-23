module

public import BoxMoments.Cluster.Packet

/-!
# Clustered interpolation from the local expansion data

The normalization is a statement about a positive-dimensional locus
after the evaluations. In particular it assumes no bound on its
dimension and makes no choice of escaping coordinate or contact point.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Cluster

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {D : Data ι} {K N : ℕ} {ρ d : ℝ}

structure Growth (D : Data ι) (Λ : Finset (ι → ℕ)) (K N : ℕ) (ρ : ℝ) where
  u : ι → ℝ
  norm : ∃ e : Λ, weight e.val u = 1
  ord : ι → Fin D.s → ℕ
  budget : ∀ i, 0 < u i → ∑ p, ord i p ≤ D.h i
  localData : ∀ i, 0 < u i → ∀ p, 0 < D.residual N p →
    ∃ W : Packet Λ K (D.m p) (D.A p) ρ, u i - step ρ (D.m p) * ord i p ≤ W.g

theorem Growth.contradiction (G : Growth D Λ K N ρ)
    (Q : Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) (hd : 0 < degree Λ)
    (h : D.Strict Λ N ρ) : False := by
  obtain ⟨e,he⟩ := G.norm
  obtain ⟨i,hi⟩ := Data.factor h hr hr' hd e he
  have hp := Data.positive h e hr'
  have hrp : 0 < R ρ := by unfold R; positivity
  have hui : 0 < G.u i := lt_of_le_of_lt (by unfold eta Data.heights; positivity) hi
  obtain ⟨p,ht,ho⟩ := D.locate hp (G.ord i) (G.budget i hui)
  obtain ⟨W,hw⟩ := G.localData i hui p ht
  have hf : step ρ (D.m p) * G.ord i p ≤ R ρ * D.heights i / D.reduced N := by
    rw [step,div_mul_eq_mul_div,div_le_div_iff₀ (Nat.cast_pos.mpr (D.pos p)) hp,
      mul_assoc,mul_assoc,mul_comm (D.heights i)]
    exact mul_le_mul_of_nonneg_left ho hrp.le
  have hb := W.ceiling Q hk hr (Nat.lt_of_sub_pos ht)
  linarith

/-- Each chosen point imposes at most n linear equations. This version
allows evaluations at the entire support, including discarded points. -/
theorem interpolation (Q : Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1)
    (hd : 0 < degree Λ) (h : D.Strict Λ N ρ)
    (move : (Fintype.card ι : ℝ) * (∑ p, (count K (D.m p) : ℝ)) < d →
      Nonempty (Growth D Λ K N ρ)) :
    d ≤ (Fintype.card ι : ℝ) * (rate K * D.total + D.s) := by
  by_contra! hn
  obtain ⟨G⟩ := move ((mul_le_mul_of_nonneg_left (cost D.m hk) (Nat.cast_nonneg _)).trans_lt hn)
  exact G.contradiction Q hk hr hr' hd h

end BoxMoments.Cluster
