module

public import BoxMoments.Reductions.Grid

/-!
# Dependence on fixed classes and on one extra digit
-/

@[expose] public section

namespace BoxMoments.Reductions

open Periods Periods.Triangle Patch CubeRatios

variable {p P M D H : ℕ} {x y u v t t' : ℤ} {e : Link p P M}

theorem Link.At.same (h : e.At t x y) (h' : e.At t' u v)
    (hx : (x:ZMod p) = u) (hy : (y:ZMod p) = v) : (t:ZMod p) = t' := by
  have he := h.cast
  rw [hx,hy] at he
  exact h'.left.mul_right_cancel (h'.right.mul_right_cancel (he.symm.trans h'.cast))

theorem Link.Base.same_read (h : e.Base D H t x y) (h' : e.Base D H t' u v)
    (he : P = p) (hx : (x:ZMod p) = u) (hy : (y:ZMod p) = v) :
    read p h.edge = read p h'.edge := by
  have ht := h.point.same h'.point hx hy
  have hp := Int.natCast_ne_zero.mpr e.prime.ne_zero
  simp only [CubeRatios.read,edge,he,Int.mul_ediv_cancel_left _ hp,Int.cast_sub,Int.cast_mul,Int.cast_neg,
    hx,hy,ht]

theorem step_cast {E : Points} {f : Triple → ℤ} {x y : Triple} (h : Step E f M)
    (hd : p ∣ M) (hx : x ∈ E) (hy : y ∈ E) :
    (f x:ZMod p) = f y :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ((Int.ofNat_dvd.mpr hd).trans (h y hy x hx))

theorem extra {n : ℕ} (hc : n.Coprime p) (hp : p.Prime) (h : (u:ZMod (p^2)) = x)
    (he : rescale x (p*n) y = u) : (y:ZMod p) = 0 := by
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  rw [← he,rescale,Int.cast_id,add_sub_cancel_left,Nat.cast_mul,Nat.cast_pow,sq,mul_assoc,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)] at hh
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Secants.cancel (by rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc) hh

namespace Grid

variable {g : Grid} {E : Points} {x y t t' : Triple}

theorem Classes.same_left (h : g.Classes E) (hs : g.S = g.s)
    (hx : x ∈ E) (hy : y ∈ E) (ht : g.At t x) (hu : g.At t' y) :
    read g.s ht.triangle.left = read g.s hu.triangle.left :=
  ht.leftBase.same_read hu.leftBase hs
    (step_cast h.first (g.left.mark.trans (dvd_mul_left _ _)) hx hy)
    (step_cast h.third (g.left.mark.trans (dvd_mul_right _ _)) hx hy)

theorem Classes.same_right (h : g.Classes E) (hr : g.R = g.r)
    (hx : x ∈ E) (hy : y ∈ E) (ht : g.At t x) (hu : g.At t' y) :
    read g.r ht.triangle.right = read g.r hu.triangle.right :=
  ht.rightBase.same_read hu.rightBase hr
    (step_cast h.second (g.right.mark.trans (dvd_mul_left _ _)) hx hy)
    (step_cast h.third (g.right.mark.trans (dvd_mul_left _ _)) hx hy)

theorem Classes.extra (h : g.Classes E) (hp : g.P = g.p)
    (hx : x ∈ E) (hy : y ∈ E) (he : (one y:ZMod (g.p^2)) = one x) :
    (one (g.translate x y):ZMod g.p) = 0 := by
  have hv := h.first.recover hx hy
  have hh : g.DX = g.p*g.S := by rw [DX,hp]
  conv_lhs at hv => arg 2; rw [hh]
  exact Reductions.extra (g.ps.symm.of_dvd_right g.core.mark) g.core.prime he hv

end Grid

end BoxMoments.Reductions
