module

public import BoxMoments.Jets.Conclusion
public import BoxMoments.Deformations.Reduction

/-!
# Equations on the amplified source for the identity comparison

The curve data give regular power series expansions at ordinary marked
points. We derive the finite tests and pull them back to an affine chart
of maps, using one copy of the equations fixing the parameters and poles.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Poles Dimension Jets

variable {ι : Type*} [Fintype ι] {K r e : ℕ}

structure IdentityBase (ι : Type*) (r : ℕ) where
  S : Source
  profile : Profile
  poles : Fin r → ι → S.α →₀ ℕ

namespace IdentityBase

variable (D : IdentityBase ι r)

def heights (j : Fin r) := ∑ i, Curve.degree (D.poles j i)

def degree (K : ℕ) := D.profile.degree +
  (Fintype.card ι:ℝ) / K * ∑ j, (D.heights j:ℝ)

structure Amplified (D : IdentityBase ι r) (K e : ℕ) where
  chart : Chart D.S.k D.profile e 0
  tangent : Tangent chart
  site : Fin r → CurveData D.S.k D.S.F D.S.α ι
  poles : ∀ j i, (site j).B i = e • D.poles j i
  marked : ∀ j, (site j).m = (site j).total / K + 1
  free : ∀ j, (site j).free K
  recovery : Recovery chart.family (fun j => (site j).locus) (fun j => (site j).a)

namespace Amplified

variable {D} (A : D.Amplified K e)

theorem total (he : 0 < e) (j : Fin r) :
    (A.site j).total = e * D.heights j := by
  simp only [CurveData.total,heights,A.poles,Deformations.degree he,mul_sum]

theorem cost (hk : 0 < K) (he : 0 < e) (j : Fin r) :
    (number (A.site j).locus (A.site j).a:ℝ) ≤
      (Fintype.card ι:ℝ) / K * (e * (D.heights j:ℝ)) + Fintype.card ι := by
  have hh := (A.site j).cost hk (A.free j) ((A.site j).enough hk (A.marked j))
  rw [A.marked,A.total he] at hh
  refine (Nat.cast_le (α := ℝ) |>.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hu : ((e * D.heights j / K:ℕ):ℝ) ≤ (e:ℝ) * D.heights j / K :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by
      exact_mod_cast Nat.div_mul_le_self (e * D.heights j) K)
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hu 1)
    (Nat.cast_nonneg (Fintype.card ι))).trans (le_of_eq (by ring))

include A in
theorem bound (hk : 0 < K) (he : 0 < e) :
    -(e:ℝ) * D.degree K + D.profile.constant ≤ r * (Fintype.card ι:ℝ) := by
  obtain ⟨H⟩ := A.recovery.project
  have ht := (A.tangent.estimate H).trans
    (sum_le_sum (s := univ) fun j _ => A.cost hk he j)
  rw [Nat.cast_zero,sub_zero,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,← mul_sum] at ht
  unfold IdentityBase.degree
  linarith only [ht]

end Amplified

end IdentityBase

end BoxMoments.Deformations
