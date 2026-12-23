module

public import BoxMoments.Projection.Tests

/-!
# An explicit projection bound

The entire construction up to and including the small area,
regularity and the description of the fibres is unconditional.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection.System

open Periods Patch

variable {J : System} {S : Size} {v w : Triple} {G g : ℕ}

structure QuotientData (J : System) (S : Size) where
  v : Triple
  g : ℕ
  D : Basis v
  positive : 0 < g
  minimum : J.Minimum S (scale g v)
  reduced : S.width D.a * S.width D.b ≤ 6*S.radius v

theorem reduce (J : System) (S : Size) : Nonempty (QuotientData J S) := by
  obtain ⟨w,hw⟩ := J.shortest S
  obtain ⟨v,g,hg,rfl,hv⟩ := complete hw.ne
  obtain ⟨D,hd⟩ := S.choose hv
  exact ⟨⟨v,g,D,hg,hw,hd⟩⟩

namespace QuotientData

variable (Q : QuotientData J S)

theorem account : Q.g * J.projected Q.g = J.N :=
  accounting (Q.minimum.dvd Q.positive)

theorem projected_le : J.projected Q.g ≤ J.N :=
  Nat.le_of_dvd J.pos ⟨Q.g,Q.account.symm.trans (Nat.mul_comm _ _)⟩

theorem area :
    (S.width Q.D.a * S.width Q.D.b * Q.g)^3 ≤ 6^3*(J.N*J.K*S.volume^2) := by
  -- First compare with six times the shortest radius, then cube.
  exact le_trans (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ Q.reduced).trans
    (le_of_eq (show 6*S.radius Q.v*Q.g = 6*S.radius (scale Q.g Q.v) by
      rw [Size.radius_scale]; ring))) _)
    (by rw [mul_pow]; exact Nat.mul_le_mul_left _ Q.minimum.bound)

theorem small (h : J.K*S.volume^2*(6*G)^3 ≤ J.N^2) :
    S.width Q.D.a * S.width Q.D.b * G ≤ J.projected Q.g := by
  apply Nat.le_of_mul_le_mul_left _ Q.positive
  rw [Q.account]
  apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
  calc
    _ = (S.width Q.D.a * S.width Q.D.b * Q.g)^3 * G^3 := by ring
    _ ≤ 6^3*(J.N*J.K*S.volume^2)*G^3 := Nat.mul_le_mul_right _ Q.area
    _ = J.N*(J.K*S.volume^2*(6*G)^3) := by ring
    _ ≤ J.N*J.N^2 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end QuotientData

end BoxMoments.Projection.System
