module

public import BoxMoments.Deformations.Identity
public import BoxMoments.PathGeometry.Movement

/-!
# The exact-equation case of the simultaneous comparison

The identity is only needed for the original numerical degree.
The pole degrees after amplification and the exclusion of a negative
ray follow from the curve data and the charts at the field-size powers.
-/

@[expose] public section

noncomputable section

open Filter

namespace BoxMoments.Deformations

open Geometry

variable {ι : Type*} [Fintype ι] {K r : ℕ} {Y : Numerical (Option Empty)}

def ExactReductions (ι : Type*) [Fintype ι] (K r : ℕ) (Y : Numerical (Option Empty)) :=
  ∀ a ∈ Y.ray, ∃ D : IdentityBase ι r, a none = D.degree K ∧
    ∀ n : ℕ, Nonempty (D.Amplified K (D.S.p^(D.S.b*n)))

theorem ExactReductions.compare (h : ExactReductions ι K r Y) (hk : 0 < K) :
    ∀ a ∈ Y.ray, ¬∀ i, a i < 0 := by
  intro a ha hn
  obtain ⟨D,hd,hu⟩ := h a ha
  apply PathGeometry.slope (c := D.profile.constant) (A := r * (Fintype.card ι : ℝ)) (hn none)
  rw [hd]
  apply powers D.S.prime D.S.positive
  intro n
  obtain ⟨A⟩ := hu n
  exact A.bound hk (pow_pos D.S.prime.pos _)

theorem ExactReductions.comparison (h : ExactReductions ι K r Y) (hk : 0 < K) :
    Y.Meets := Y.comparison (h.compare hk)

end BoxMoments.Deformations
