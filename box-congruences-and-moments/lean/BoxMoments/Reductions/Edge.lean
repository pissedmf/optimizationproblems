module

public import BoxMoments.CubeRatios.Profile

/-!
# Reducing a two-input reciprocal congruence about one solution

The class step contains P at this prime. Its other factors are
units. The modulus after division is M.
-/

@[expose] public section

namespace BoxMoments.Reductions

open Periods CubeRatios

structure Link (p P M : ℕ) where
  c : ℤ
  f : ℤ
  prime : p.Prime
  odd : p ≠ 2
  left : IsUnit (c : ZMod p)
  right : IsUnit (f : ZMod p)
  mark : p ∣ P
  remaining : p ∣ M
  only : ∀ q : ℕ, q.Prime → q ∣ M → q = p
  positive : 0 < P
  modulus : 0 < M

namespace Link

variable {p P M D H : ℕ} {e : Link p P M} {x y t a b : ℤ}

structure At (e : Link p P M) (t x y : ℤ) : Prop where
  left : IsUnit (x:ZMod p)
  right : IsUnit (y:ZMod p)
  relation : EqualAt (P*M) e.c e.f t x y

theorem At.cast (h : e.At t x y) :
    (e.c:ZMod p)*y+e.f*x = (t:ZMod p)*x*y :=
  (h.relation.down (e.mark.trans (dvd_mul_right _ _))).cast

theorem At.first (h : e.At t x y) :
    IsUnit ((e.f-t*y:ℤ):ZMod p) := by
  have he : ((e.f-t*y:ℤ):ZMod p)*x = -((e.c:ZMod p)*y) := by
    rw [Int.cast_sub,Int.cast_mul]
    linear_combination h.cast
  apply isUnit_of_mul_isUnit_left (y := (x:ZMod p))
  rw [he]
  exact (e.left.mul h.right).neg

theorem At.second (h : e.At t x y) :
    IsUnit ((e.c-t*x:ℤ):ZMod p) := by
  have he : ((e.c-t*x:ℤ):ZMod p)*y = -((e.f:ZMod p)*x) := by
    rw [Int.cast_sub,Int.cast_mul]
    linear_combination h.cast
  apply isUnit_of_mul_isUnit_left (y := (y:ZMod p))
  rw [he]
  exact (e.right.mul h.left).neg

structure Base (e : Link p P M) (D H : ℕ) (t x y : ℤ) : Prop where
  point : e.At t x y
  unitD : D.Coprime p
  unitH : H.Coprime p

namespace Base

variable (h : e.Base D H t x y)

def edge : Edge M where
  A := (e.f-t*y)*D
  B := (e.c-t*x)*H
  C := (P:ℤ)*(-(t*D*H))
  regular q hq hd := by
    obtain rfl := e.only q hq hd
    rw [Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr e.mark,zero_mul]
    exact ⟨h.point.first.mul ((ZMod.isUnit_iff_coprime _ _).mpr h.unitD),
      h.point.second.mul ((ZMod.isUnit_iff_coprime _ _).mpr h.unitH),rfl⟩

theorem solves (hs : e.At t (rescale x (P*D) a) (rescale y (P*H) b)) :
    h.edge.Solves a b := by
  have ht := dvd_sub hs.relation h.point.relation
  rw [Nat.cast_mul] at ht
  apply (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr e.positive.ne')).mp
  convert! ht using 1
  simp only [Edge.value,edge,rescale,Int.cast_id,Nat.cast_mul]
  ring

theorem mixed (hu : IsUnit (t:ZMod p)) : h.edge.Mixed p P := by
  refine ⟨e.prime,e.odd,-(t*D*H),rfl,?_⟩
  rw [Int.cast_neg,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact ((hu.mul ((ZMod.isUnit_iff_coprime _ _).mpr h.unitD)).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr h.unitH)).neg

theorem lifted {u : ℤ} (he : t = (p:ℤ)*u) (hu : IsUnit (u:ZMod p)) :
    h.edge.Mixed p (P*p) := by
  refine ⟨e.prime,e.odd,-(u*D*H),?_,?_⟩
  · simp only [edge,he,Nat.cast_mul]
    ring
  rw [Int.cast_neg,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact ((hu.mul ((ZMod.isUnit_iff_coprime _ _).mpr h.unitD)).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr h.unitH)).neg

end Base

end Link

end BoxMoments.Reductions
