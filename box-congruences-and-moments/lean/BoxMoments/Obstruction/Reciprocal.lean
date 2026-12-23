module

public import BoxMoments.Obstruction.CRT

/-!
# The local laws are the reduced reciprocal equations

At the edge of prime p the first input has residue a and the
second has residue 1. The phases are 1 and p−1. A relative sign
σ gives the indicated target, with exactly one factor p divided
out of the cleared equation.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Pairing

variable {q P p r s a : ℕ} {x y : ℤ} {c d : ZMod q}

def offset (p L : ℕ) (x u : ℤ) := x + (p:ℤ)*L*u

theorem expansion (p L R a : ℕ) (σ u v : ℤ) :
    (a:ℤ)*offset p R 1 v + σ*(p-1:ℤ)*offset p L a u -
      (1+σ*(p-1:ℤ))*offset p L a u*offset p R 1 v =
      (p:ℤ)*(law p L R a σ).eval u v := by
  simp only [Law.eval,law,offset,Int.cast_id]
  ring

theorem clear {m : ℕ} {X Y : ℤ} (hx : IsUnit (X:ZMod m)) (hy : IsUnit (Y:ZMod m))
    (A B C : ℤ) :
    (A:ZMod m)*(X:ZMod m)⁻¹ + (B:ZMod m)*(Y:ZMod m)⁻¹ = C ↔
      (m:ℤ) ∣ A*Y + B*X - C*X*Y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,
    Int.cast_mul,Int.cast_mul,sub_eq_zero]
  have hu := hx.mul hy
  rw [← hu.mul_left_inj,add_mul,mul_assoc (A:ZMod m),← mul_assoc (X:ZMod m)⁻¹,
    ZMod.inv_mul_of_unit _ hx,one_mul,mul_assoc (B:ZMod m),
    mul_comm (X:ZMod m) (Y:ZMod m),← mul_assoc (Y:ZMod m)⁻¹,
    ZMod.inv_mul_of_unit _ hy,one_mul,mul_comm (Y:ZMod m) (X:ZMod m),mul_assoc]

theorem step_unit {b : ℤ} (hu : IsUnit (b:ZMod p)) (L : ℕ) (u : ℤ) :
    IsUnit ((offset p L b u:ℤ):ZMod (p^5)) := by
  apply raised_unit
  simpa [offset] using hu

theorem local_equation (hp : p.Prime) (ha : IsUnit (a:ZMod p))
    (hx : (x:ZMod (p^5)) = a) (hy : (y:ZMod (p^5)) = 1)
    (hc : red (p^5) c = a) (hd : red (p^5) d = (p:ZMod (p^5))-1)
    (L R : ℕ) (σ u v : ℤ) :
    reciprocal (red (p^5) c) (offset p L x u) +
      (σ:ZMod (p^5))*reciprocal (red (p^5) d) (offset p R y v) =
        (1:ZMod (p^5)) + (σ:ZMod (p^5))*(p-1:ZMod (p^5)) ↔
      (↑(p^4):ℤ) ∣ (law p L R a σ).eval u v := by
  have h₁ : IsUnit ((a:ℤ):ZMod p) := by simpa
  have ht := clear (step_unit h₁ L u) (step_unit (b := 1) (by simp) R v)
    (a:ℤ) (σ*(p-1:ℤ)) (1+σ*(p-1:ℤ))
  rw [expansion,show p^5 = p*p^4 by ring,Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)] at ht
  rw [← show p^5 = p*p^4 by ring] at ht
  simpa only [reciprocal,hc,hd,offset,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
    Int.cast_one,hx,hy,mul_assoc] using ht

end BoxMoments.Obstruction
