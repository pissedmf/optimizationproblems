module

public import BoxMoments.Cluster.Precision

/-!
# Expansions at the points of one cluster

The analytic input is the leading polynomial of the rescaled Laurent
expansion and its Taylor expansions at the distinct evaluation points.
The proof chooses the point of small multiplicity and then uses the
order estimates for the truncated path.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.Cluster

open Witness Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {K N m a : ℕ} {ρ : ℝ}

structure Packet (Λ : Finset (ι → ℕ)) (K m a : ℕ) (ρ : ℝ) where
  g : ℝ
  k : Type
  [residue : Field k]
  P : Polynomial k
  nonzero : P ≠ 0
  degree : P.natDegree ≤ 2*m
  z : Fin (count K m) → k
  distinct : Function.Injective z
  roots : ∀ j, P.IsRoot (z j)
  L : Type
  [field : Field L]
  [closed : IsAlgClosed L]
  D : Gauge L
  c : Fin (count K m) → Entries Λ → PowerSeries L
  x : Fin (count K m) → ι → PowerSeries L
  u : Fin (count K m) → ι → PowerSeries L
  vanishes : ∀ j i, coeff 0 (u j i) = 0
  lower : ∀ j i n, D.high (coeff n (u j i)) (-g)
  leading : ∀ j, ∃ i v, D.high v g ∧ v * coeff (Polynomial.rootMultiplicity (z j) P) (u j i) = 1
  expansion : ∀ j, Expansion D (c j) (x j) (u j) (step ρ m * a) (ρ/4)
  witness : ∀ j, ∃ B ∈ Witness.tests Λ K, ∀ r, step ρ m * a < r →
    ¬D.high (origin (c j) (x j) B) r

attribute [instance] Packet.residue Packet.field Packet.closed

theorem Packet.ceiling (W : Packet Λ K m a ρ) (Q : Precision Λ K ρ N) (hk : 0 < K)
    (hr : 0 < ρ) (hm : N*a < m) : W.g ≤ eta Λ ρ := by
  by_contra! hg
  obtain ⟨j,hj,hj'⟩ := choose_root hk (Nat.zero_le _ |>.trans_lt hm)
    W.nonzero W.degree W.distinct W.roots
  have hp : 0 ≤ eta Λ ρ := by unfold eta; positivity
  have ht : Jet W.D K (W.u j) W.g := by
    obtain ⟨i,v,hv,he⟩ := W.leading j
    set l := Polynomial.rootMultiplicity (W.z j) W.P
    refine ⟨hp.trans_lt hg,W.vanishes j,W.lower j,⟨i,⟨l-1,by omega⟩⟩,v,hv,?_⟩
    change v * coeff (l-1+1) (W.u j i) = _
    rwa [Nat.sub_add_cancel hj]
  exact (Q.gap hk hr hm hg).not_ge (obstruction Q.estimate (W.expansion j) ht (W.witness j))

end BoxMoments.Cluster
