module

public import BoxMoments.Normalization.Simultaneous

/-!
# Clustered interpolation, Lemma 2.4

The input consists of the curve, pole spaces, local parameters,
orders, and the test at the initial point. The normalization and
all translated expansions are constructed in the proof.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Clustered.Site

open Dimension Normalization Poles

variable {k : Type} {F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {ρ : ℚ} {S : Site k F α Λ K N}

def equation (S : Site k F α Λ K N) (j : Λ) :=
  Cluster.value (C ∘ S.c) j (polynomial S.b)

theorem evaluates (S : Site k F α Λ K N) (x : Variables S.n → k) (j : Λ) :
    atPoint x (S.equation j) = Cluster.value S.c j (S.sections x) := by
  rw [equation,Cluster.map_value]
  have hc : atPoint x ∘ (C ∘ S.c) = S.c := funext fun _ => eval_C _
  have hu : atPoint x ∘ polynomial S.b = S.sections x := funext (Dimension.read S.b x)
  rw [hc,hu]

theorem closed {x : Variables S.n → k} (hx : x ∈ Dimension.closure S.locus) : x ∈ S.locus := by
  intro p j
  have hh := subspace hx (S.equation j) ((S.point p).vanish (S.m p)) (by
    intro y hy
    rw [S.evaluates]
    exact Or.inr (hy p j))
  rw [S.evaluates] at hh
  exact Place.atLeast.of_mem (S.pos p) hh

theorem expense_bound (S : Site k F α Λ K N) (hk : 0 < K) {δ : ℝ} (hδ : Cluster.rate K ≤ δ) :
    (expense S:ℝ) ≤ Fintype.card ι * (δ*S.data.total + S.s) := by
  rw [expense,Nat.cast_mul,Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ((Cluster.cost S.m hk).trans ?_) (Nat.cast_nonneg _)
  change _ ≤ δ * (∑ p, (S.m p:ℝ)) + S.s
  gcongr

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [IsAlgClosed k]
  {Λ : Finset (ι → ℕ)} {S : Site k F α Λ K N}

theorem interpolation (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1)
    (P : Cluster.Precision Λ K ρ N) (hs : S.data.Strict Λ N ρ) (ha : S.initial ∈ S.locus) :
    localDim S.locus S.initial ≤ (expense S:ℕ∞) := by
  have hx : S.initial ∈ Dimension.closure S.locus := zeroLocus_vanishingIdeal_le _ ha
  have hh := simultaneous (S := fun _ : Unit => S) hΛ hd hk hr hr' P (fun _ => hs)
    hx (fun _ : Empty => 0) (by simp) (fun _ => X)
    (fun _ => funext fun _ => eval_X _) (by
      intro z hz _ _
      rw [show eval z ∘ X = z from funext fun _ => eval_X _]
      exact closed hz)
    (by
      refine (Set.finite_singleton S.initial).subset ?_
      rintro z ⟨_,_,he⟩
      exact Set.mem_singleton_iff.mpr (funext fun j => by simpa using he () j))
  simpa only [localDim,Fintype.card_eq_zero,Nat.cast_zero,zero_add,Fintype.sum_unique] using hh

theorem lemma24 (hΛ : Path.Window Λ) (hd : 0 < Cluster.degree Λ)
    (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) {δ : ℝ} (hδ : Cluster.rate K ≤ δ) :
    ∃ N : ℕ, ∀ S : Site k F α Λ K N, S.data.Strict Λ N ρ → S.initial ∈ S.locus →
      ∃ n : ℕ, localDim S.locus S.initial ≤ n ∧
        (n:ℝ) ≤ Fintype.card ι * (δ*S.data.total + S.s) := by
  obtain ⟨N,⟨P⟩⟩ := Cluster.precision hk (show 0 < (ρ:ℝ) by exact_mod_cast hr) hd
  exact ⟨N,fun S hs ha => ⟨_,interpolation hΛ hd hk hr hr' P hs ha,S.expense_bound hk hδ⟩⟩

end

end BoxMoments.Clustered.Site
