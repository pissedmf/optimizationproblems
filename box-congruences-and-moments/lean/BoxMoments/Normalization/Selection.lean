module

public import BoxMoments.Normalization.Tests

/-!
# Choosing the site where the normalization is sharp

A finite fibre over the initial coordinates is sufficient. All
fixed equations of the family will be counted just once.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Normalization

open Clustered Dimension Scaling

variable {k σ : Type} [Field k] {I : Ideal (Ring σ k)} {x : σ → k}
  {F α ι : Type*} [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ}
  {J A : Type*} {S : J → Site k F α Λ K N}

abbrev Coordinates (σ : Type) (S : J → Site k F α Λ K N) :=
  ∀ j, Variables (S j).n → Ring σ k

abbrev Entries (S : J → Site k F α Λ K N) := Σ j, Products Λ (S j).n

def vector (b : Coordinates σ S) (e : Entries S) := product (b e.1) e.2

variable [Finite σ] [IsAlgClosed k]

theorem moves (G : Generic I x) (b : Coordinates σ S) (g : A → Ring σ k)
    (hg : ∀ a, G.a (g a) = 0)
    (hf : {z ∈ zeroLocus k I | (∀ a, eval z (g a) = 0) ∧
      ∀ j v, eval z (b j v) = eval x (b j v)}.Finite) :
    ∃ j v, G.a (center x (b j) v) ≠ 0 := by
  by_contra! he
  refine G.infinite (hf.subset fun z hz => ?_)
  obtain ⟨hi,hg'⟩ := G.family g hg z hz
  refine ⟨hi,hg',fun j v => ?_⟩
  have hh := mem_zeroLocus_iff.mp hz _ (RingHom.mem_ker.mpr (he j v))
  rwa [aeval_eq_eval,center,map_sub,eval_C,sub_eq_zero] at hh

variable [DecidableEq ι]

omit [Finite σ] [IsAlgClosed k] in
theorem visible (G : Generic I x) (hΛ : Path.Window Λ) (b : Coordinates σ S)
    (hb : ∃ j v, G.a (center x (b j) v) ≠ 0) :
    ∃ l, G.a (vector (S := S) (fun j => center x (b j)) l) ≠
      G.constants (eval x (vector (S := S) (fun j => center x (b j)) l)) := by
  obtain ⟨j,v,hv⟩ := hb
  refine ⟨⟨j,axisIndex hΛ v⟩,?_⟩
  change G.a (product _ (axisIndex hΛ v)) ≠ G.constants (eval x (product _ (axisIndex hΛ v)))
  rw [axis_product,center_zero,map_zero]
  exact hv

omit [Finite σ] [IsAlgClosed k] in
theorem select [Fintype J] (G : Generic I x) (hΛ : Path.Window Λ) (b : Coordinates σ S)
    (hb : ∃ j v, G.a (center x (b j) v) ≠ 0) {d : ℕ} (hd : 0 < d) :
    ∃ (D : Scale G.L), D.Constants G.constants ∧ D.Exact (G.t^d) 1 ∧
      ∃ j u, Directions D (S j) (G.a ∘ center x (b j)) u := by
  obtain ⟨D,hf,ht,hl,⟨j,e⟩,he⟩ := G.normalized _ (visible G hΛ b hb) hd
  refine ⟨D,hf,ht,j,directions hΛ ht (fun a => ?_) ⟨e,?_⟩⟩
  · have hu := hl ⟨j,a⟩
    rw [vector,map_product] at hu
    exact hu
  rw [vector,map_product] at he
  exact he

end BoxMoments.Normalization
