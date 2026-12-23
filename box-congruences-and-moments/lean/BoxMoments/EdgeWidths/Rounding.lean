module

public import BoxMoments.Conflicts.Mass

/-!
# Rounding the lengths on a class

Use integer widths at every step. The loss in volume is at most
eight when none of the original intervals is short.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts

def rounded (H D : ℕ) := (H-1)/D + 1

variable {X D Y : ℕ}

theorem cover (hd : 0 < D) (x : ℕ) : x ≤ D * rounded x D := by
  have hm := Nat.mod_add_div (x-1) D
  have hl := Nat.mod_lt (x-1) hd
  rw [rounded,mul_add,mul_one]
  omega

theorem cap (hd : 0 < D) (hx : 0 < X) (he : X ≤ D * Y) : rounded X D ≤ Y := by
  change (X-1)/D < Y
  rw [Nat.div_lt_iff_lt_mul hd,mul_comm Y]
  omega

theorem pay (hx : D < X) : D * rounded X D ≤ 2 * X := by
  have hl := Nat.mul_div_le (X-1) D
  rw [rounded,mul_add,mul_one]
  omega

variable {N : Powers} {g : Grid} {H : Index → ℕ} {G T : ℕ} {B : Layout}

structure Capacity (B : Layout) (g : Grid) (H : Index → ℕ) : Prop where
  x : H B.i ≤ g.DX*(g.M*g.L)
  y : H B.j ≤ g.DY*(g.M*g.N)
  z : H B.k ≤ g.DZ*(g.L*g.N)

theorem Capacity.widths (h : Capacity B g H) (hh : ∀ i, 0 < H i) :
    B.Widths g H (rounded (H B.i) g.DX) (rounded (H B.j) g.DY)
      (rounded (H B.k) g.DZ) :=
  ⟨cover g.dx _,cover g.dy _,cover g.dz _,cap g.dx (hh _) h.x,
    cap g.dy (hh _) h.y,cap g.dz (hh _) h.z⟩

theorem product (hn : ¬B.Narrow g H)
    (hv : 8 * size H univ * G^4 ≤ g.DX*g.DY*g.DZ*T) :
    rounded (H B.i) g.DX * rounded (H B.j) g.DY * rounded (H B.k) g.DZ * G^4 ≤ T := by
  unfold Layout.Narrow at hn
  push Not at hn
  rw [size,B.prod] at hv
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos g.dx g.dy) g.dz)
  refine le_trans ?_ hv
  convert! Nat.mul_le_mul_right (G^4)
    (Nat.mul_le_mul (Nat.mul_le_mul (pay hn.1) (pay hn.2.1)) (pay hn.2.2)) using 1 <;> ring

variable {q : ℕ} [NeZero q] {c : Index → ZMod q}

theorem capacity (h : N.Orders B (indices c)) (he : q = N.Q) (ho : N.Odd)
    (u : Mark N.a) (v : Mark N.b) (w : Mark N.d)
    (hw : ∀ J, size H J ≤ modulus c J) : Capacity B (h.grid he ho u v w) H := by
  have hu : N.M = N.p^u.val*N.p^(N.a-u.val) := by
    rw [← pow_add,Nat.add_sub_of_le (by have := u.half; omega)]; rfl
  have hv : N.L = N.s^v.val*N.s^(N.b-v.val) := by
    rw [← pow_add,Nat.add_sub_of_le (by have := v.half; omega)]; rfl
  have ht : N.R = N.r^w.val*N.r^(N.d-w.val) := by
    rw [← pow_add,Nat.add_sub_of_le (by have := w.half; omega)]; rfl
  have h₀ (i : Index) : H i ≤ indices c i := by
    simpa [size,modulus,indices] using hw {i}
  constructor
  · refine (h₀ _).trans_eq ?_
    rw [h.i,hu,hv,mul_mul_mul_comm]
    rfl
  · refine (h₀ _).trans_eq ?_
    rw [h.j,hu,ht,mul_mul_mul_comm]
    rfl
  refine (h₀ _).trans_eq ?_
  rw [h.k,hv,ht,mul_mul_mul_comm]
  rfl

end BoxMoments.EdgeWidths
