module

public import BoxMoments.Periods.Edges

/-!
# Integral coordinates for the quotient by a primitive direction
-/

@[expose] public section

namespace BoxMoments.Periods

structure Axes where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  relation : b*c-a*d = 1

namespace Axes

variable (D : Axes)

theorem extend {a b : ℤ} (h : IsCoprime a b) : ∃ c d : ℤ, b*c-a*d = 1 := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨v,-u,by linear_combination h⟩

theorem primitive : IsCoprime D.a D.b := ⟨-D.d,D.c,by linear_combination D.relation⟩

theorem over (R : Type*) [CommRing R] :
    (D.b:R)*D.c-(D.a:R)*D.d = 1 := by
  rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_sub,D.relation,Int.cast_one]

variable {R : Type*} [CommRing R]

def across (x y : R) := (D.b:R)*x - (D.a:R)*y
def along (x y : R) := (D.c:R)*y - (D.d:R)*x
def first (u v : R) := (D.c:R)*u + (D.a:R)*v
def second (u v : R) := (D.d:R)*u + (D.b:R)*v

theorem left (x y : R) : D.first (D.across x y) (D.along x y) = x := by
  unfold first across along
  linear_combination x * D.over R

theorem right (x y : R) : D.second (D.across x y) (D.along x y) = y := by
  unfold second across along
  linear_combination y * D.over R

theorem transverse {p : ℕ} {A B : ZMod p} (ha : A ≠ 0)
    (hz : A*D.a+B*D.b = 0) : A*D.c+B*D.d ≠ 0 := by
  intro he
  apply ha
  linear_combination (D.b:ZMod p)*he - (D.d:ZMod p)*hz - A * D.over (ZMod p)

theorem axis {p : ℕ} {A B : ZMod p} (ha : IsUnit A) (hb : IsUnit B)
    (hz : A*D.a+B*D.b = 0) : IsUnit (D.a:ZMod p) ∧ IsUnit (D.b:ZMod p) := by
  have ht : (D.a:ZMod p)*(-(A*D.c+B*D.d)) = B := by
    linear_combination -(D.c:ZMod p)*hz + B * D.over (ZMod p)
  have hs : (D.b:ZMod p)*(A*D.c+B*D.d) = A := by
    linear_combination (D.d:ZMod p)*hz + A * D.over (ZMod p)
  exact ⟨isUnit_of_mul_isUnit_left (ht.symm ▸ hb),isUnit_of_mul_isUnit_left (hs.symm ▸ ha)⟩

end Axes

end BoxMoments.Periods
