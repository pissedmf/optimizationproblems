module

public import BoxMoments.Periods.Short

/-!
# Periods with a vanishing third coordinate

The central equation has modulus TF and mixed coefficient divisible
by T. The other equations have moduli L and R. We prescribe periods
divisible by L and R on the corresponding two coordinates.
-/

@[expose] public section

namespace BoxMoments.Periods

open Pairing

structure Frame where
  T : ℕ
  F : ℕ
  L : ℕ
  R : ℕ
  A : ℤ
  B : ℤ
  ht : 0 < T
  hf : 0 < F
  hl : 0 < L
  hr : 0 < R
  cl : (T*F).Coprime L
  cr : (T*F).Coprime R
  lr : L.Coprime R
  first : IsUnit (A : ZMod T)
  second : IsUnit (B : ZMod T)
  size : T ≤ F^2

namespace Frame

variable (S : Frame)

def N := S.T*S.F*S.L*S.R

theorem pos : 0 < S.N := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos S.ht S.hf) S.hl) S.hr

def Period (u v : ℤ) :=
  (↑(S.F*S.L):ℤ) ∣ u ∧ (↑(S.F*S.R):ℤ) ∣ v ∧
  (↑(S.T*S.F):ℤ) ∣ S.A*u + S.B*v

/-- The bounds on the projected area before dividing out the content. -/
def Fits (X Y Z G : ℕ) (u v : ℤ) :=
  u.natAbs*Y*Z*G ≤ S.N ∧ v.natAbs*X*Z*G ≤ S.N

structure Wide (X Y Z G : ℕ) : Prop where
  x : 0 < X
  y : 0 < Y
  z : 0 < Z
  gap : 0 < G
  west : S.L < X*Z*G
  east : S.R < Y*Z*G
  area : X*Y*Z^2*G^2 ≤ S.T*S.L*S.R

variable {S} {X Y Z G : ℕ} {u v : ℤ}

theorem Wide.exists (h : S.Wide X Y Z G) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ S.Period u v ∧ S.Fits X Y Z G u v := by
  have hx := Nat.mul_pos (Nat.mul_pos h.x h.z) h.gap
  have hy := Nat.mul_pos (Nat.mul_pos h.y h.z) h.gap
  have ha : IsUnit ((S.A*(S.L:ℤ) : ℤ) : ZMod S.T) := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact S.first.mul ((ZMod.isUnit_iff_coprime _ _).mpr
      (S.cl.of_dvd_left (dvd_mul_right _ _)).symm)
  have hb : IsUnit ((S.B*(S.R:ℤ) : ℤ) : ZMod S.T) := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact S.second.mul ((ZMod.isUnit_iff_coprime _ _).mpr
      (S.cr.of_dvd_left (dvd_mul_right _ _)).symm)
  have hv : S.T * (Y*Z*G*(X*Z*G)) ≤ (S.T*S.R)*(S.T*S.L) := by
    simpa only [show Y*Z*G*(X*Z*G) = X*Y*Z^2*G^2 by ring,
      show S.T*(S.T*S.L*S.R) = S.T*S.R*(S.T*S.L) by ring] using
        (Nat.mul_le_mul_left S.T h.area)
  obtain ⟨x,y,h₁,h₂,h₃,h₄,h₅⟩ := scaled hy hx S.ht
    (Nat.mul_lt_mul_of_pos_left h.east S.ht) (Nat.mul_lt_mul_of_pos_left h.west S.ht)
    hv _ _ ha hb
  have hl := Nat.mul_pos S.hf S.hl
  have hr := Nat.mul_pos S.hf S.hr
  refine ⟨(↑(S.F*S.L):ℤ)*x,(↑(S.F*S.R):ℤ)*y,mul_ne_zero (by positivity) h₁,
    mul_ne_zero (by positivity) h₂,⟨dvd_mul_right _ _,dvd_mul_right _ _,?_⟩,?_,?_⟩
  · convert! mul_dvd_mul h₅ (dvd_refl (S.F:ℤ)) using 1
    push_cast
    ring
  · rw [Int.natAbs_mul,Int.natAbs_natCast,N]
    convert Nat.mul_le_mul_left (S.F*S.L) h₃ using 1 <;> ring
  · rw [Int.natAbs_mul,Int.natAbs_natCast,N]
    convert Nat.mul_le_mul_left (S.F*S.R) h₄ using 1 <;> ring

end Frame

end BoxMoments.Periods
