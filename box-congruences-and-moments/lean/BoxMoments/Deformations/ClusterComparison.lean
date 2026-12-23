module

public import BoxMoments.Deformations.ClusterBase

/-!
# Simultaneous comparison for the polynomial path classes

The original curve and its reductions determine the degree vector.
There is no hypothesis on the growth of escaping vectors or on
local dimensions of individual projected loci.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Deformations

open Geometry PathGeometry

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K N r : ℕ}
  {ρ : ℚ} {Y : Numerical (Option (Labels Λ r))}

def ClusterReductions (Λ : Finset (ι → ℕ)) (K N : ℕ) (ρ : ℝ) (r : ℕ)
    (Y : Numerical (Option (Labels Λ r))) :=
  ∀ a ∈ Y.ray, ∃ B : ClusterBase Λ K N r, a = B.classes ρ ∧
    ∀ n : ℕ, Nonempty (B.Amplified n)

variable [DecidableEq ι]

theorem ClusterReductions.compare (h : ClusterReductions Λ K N ρ r Y)
    (P : Cluster.Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < (ρ:ℝ)) (hr' : (ρ:ℝ) < 1)
    (hd : 0 < Cluster.degree Λ) (hΛ : Path.Window Λ) :
    ∀ a ∈ Y.ray, ¬∀ i, a i < 0 := by
  intro a ha hn
  obtain ⟨B,rfl,hb⟩ := h a ha
  apply slope (c := B.profile.constant) (A := B.residual) (hn none)
  apply powers B.S.prime B.S.positive
  intro n
  obtain ⟨D⟩ := hb n
  exact D.bound hΛ hd hk (by exact_mod_cast hr) (by exact_mod_cast hr') P (fun _ => hn _)

theorem ClusterReductions.comparison (h : ClusterReductions Λ K N ρ r Y)
    (P : Cluster.Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < (ρ:ℝ)) (hr' : (ρ:ℝ) < 1)
    (hd : 0 < Cluster.degree Λ) (hΛ : Path.Window Λ) : Y.Meets :=
  Y.comparison (h.compare P hk hr hr' hd hΛ)

end BoxMoments.Deformations
