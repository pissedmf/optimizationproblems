module

public import BoxMoments.Normalization.Selection

/-!
# Simultaneous clustered interpolation on an affine family

Take the extra linear conditions at every marked point of every
site. A failure of the bound gives one normalized deformation and
one site violating the finite obstruction. No additivity of local
dimensions under projection is assumed.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Normalization

open Clustered Dimension Scaling

variable {k σ : Type} [Field k] {I : Ideal (Ring σ k)} {x : σ → k}
  {F α ι : Type*} [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ}
  {J A : Type*} {S : J → Site k F α Λ K N}
  [Finite σ] [IsAlgClosed k] [DecidableEq ι] [Fintype J] [Fintype A] {ρ : ℚ}

theorem simultaneous (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1)
    (P : Cluster.Precision Λ K ρ N) (hs : ∀ j, (S j).data.Strict Λ N ρ)
    (hx : x ∈ zeroLocus k I) (g : A → Ring σ k) (hg : ∀ a, eval x (g a) = 0)
    (b : Coordinates σ S) (hb : ∀ j, eval x ∘ b j = (S j).initial)
    (hv : ∀ z ∈ zeroLocus k I, (∀ a, eval z (g a) = 0) → ∀ j, eval z ∘ b j ∈ (S j).locus)
    (hf : {z ∈ zeroLocus k I | (∀ a, eval z (g a) = 0) ∧
      ∀ j v, eval z (b j v) = eval x (b j v)}.Finite) :
    (atIdeal I x).height ≤ (Fintype.card A:ℕ∞) + ↑(∑ j, expense (S j)) := by
  let C j := Classical.choice (conditions (S j))
  let m : (Σ j, Fin (S j).s) → ℕ := fun v => (S v.1).m v.2
  obtain ⟨E⟩ := powers (m := m) hr (fun v => (S v.1).pos v.2)
  let e j (p : Fin (S j).s) := E.e ⟨j,p⟩
  let cut : A ⊕ (Σ j, Tests (S j)) → Polynomial (Ring σ k) :=
    Sum.elim (Polynomial.C ∘ g) fun v => test (C v.1) (e v.1) (center x (b v.1)) v.2
  have hc (i) : sectionMap x (cut i) = 0 := by
    rcases i with i|⟨j,i⟩
    · change Polynomial.map (eval x) (Polynomial.C (g i)) = 0
      rw [Polynomial.map_C,hg,map_zero]
    exact test_zero _ _ _ (center_zero x (b j)) _
  by_contra! hh
  obtain ⟨G,hG⟩ := generate hx cut hc (by
    rwa [Fintype.card_sum,Fintype.card_sigma,Nat.cast_add,show
      (∑ j, Fintype.card (Tests (S j))) = ∑ j, expense (S j) from
      sum_congr rfl (fun _ _ => card_tests _)])
  have hg' (a) : G.a (g a) = 0 := hG (.inl a)
  obtain ⟨D,h₀,ht,j,u,hu⟩ := select G hΛ b (moves G b g hg' hf) E.positive
  have hy : OnLocus (S j).locus G.constants
      (G.constants ∘ (S j).initial + G.a ∘ center x (b j)) := by
    rw [center_point (S := S j) G (b j) (hb j)]
    refine G.on_locus _ fun z hz => ?_
    obtain ⟨hz',hz''⟩ := G.family g hg' z hz
    exact hv z hz' hz'' j
  refine exclude P hk (by exact_mod_cast hr) (by exact_mod_cast hr') hd (hs j)
    (C j) h₀ hy hu (fun p => G.t^(e j p)) (fun p => E.exact ht ⟨j,p⟩) ?_
  intro p l i
  have h : G.f (test (C j) (e j) (center x (b j)) ⟨p,l,i⟩) = 0 :=
    hG (.inr ⟨j,p,l,i⟩)
  rw [test_map] at h
  exact h

end BoxMoments.Normalization
