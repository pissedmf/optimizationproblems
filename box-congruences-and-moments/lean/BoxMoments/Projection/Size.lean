module

public import BoxMoments.Projection.Rows

/-!
# Weighted norm and the widths of integral linear forms

The integer radius is the norm of a displacement times the volume.
Using the complementary two widths keeps the estimates integral.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Projection

open Periods

structure Size where
  X : ℕ
  Y : ℕ
  Z : ℕ
  hx : 0 < X
  hy : 0 < Y
  hz : 0 < Z

namespace Size

variable (S : Size)

def volume := S.X*S.Y*S.Z

def stretch (a : Triple) : Triple := (one a * S.X,two a * S.Y,three a * S.Z)

def width (a : Triple) :=
  (one a).natAbs*S.X + (two a).natAbs*S.Y + (three a).natAbs*S.Z

def radius (w : Triple) :=
  max ((one w).natAbs*(S.Y*S.Z))
    (max ((two w).natAbs*(S.X*S.Z)) ((three w).natAbs*(S.X*S.Y)))

theorem pos : 0 < S.volume := Nat.mul_pos (Nat.mul_pos S.hx S.hy) S.hz

theorem radius_scale (g : ℕ) (v : Triple) : S.radius (scale g v) = g*S.radius v := by
  simp only [radius,scale,one,two,three,Int.natAbs_mul,Int.natAbs_natCast,
    ← Nat.mul_max_mul_left]
  congr 1
  · ring
  congr 1 <;> ring

theorem radius_pos {v : Triple} (hv : v ≠ 0) : 0 < S.radius v := by
  have hx := S.hx.ne'
  have hy := S.hy.ne'
  have hz := S.hz.ne'
  contrapose! hv
  simp [radius,one,two,three,hx,hy,hz] at hv
  exact Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2)

theorem width_pos {a : Triple} (ha : a ≠ 0) : 0 < S.width a := by
  have hx := S.hx.ne'
  have hy := S.hy.ne'
  have hz := S.hz.ne'
  contrapose! ha
  simp [width,one,two,three,hx,hy,hz] at ha
  exact Prod.ext ha.1.1 (Prod.ext ha.1.2 ha.2)

variable {v : Triple}

theorem widths_pos (D : Basis v) : 0 < S.width D.a ∧ 0 < S.width D.b := by
  constructor <;> apply S.width_pos <;> intro h <;> apply D.nz <;>
    rw [← D.normal,h] <;> simp [cross,one,two,three]

theorem cross_stretch (a b : Triple) :
    cross (S.stretch a) (S.stretch b) =
      (one (cross a b)*(S.Y*S.Z:ℕ),two (cross a b)*(S.X*S.Z:ℕ),
        three (cross a b)*(S.X*S.Y:ℕ)) := by
  simp only [cross,stretch,one,two,three,Prod.mk.injEq,Nat.cast_mul]
  exact ⟨by ring,by ring,by ring⟩

theorem spread {E : Points} (h : Box E S.X S.Y S.Z) (a : Triple) (ha : 0 < S.width a) :
    Patch.Spread E (dot a) (S.width a) := by
  intro t ht u hu
  have he : dot a t - dot a u = one a*(one t-one u)+two a*(two t-two u)+
      three a*(three t-three u) := by unfold dot; ring
  rw [he]
  apply (Int.natAbs_add_le _ _).trans_lt
  apply (Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans_lt
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
  have h₁ := h.first t ht u hu
  have h₂ := h.second t ht u hu
  have h₃ := h.third t ht u hu
  unfold width at *
  have mul (a b c : ℕ) (h : b < c) : a*b+a ≤ a*c := by
    simpa [mul_add] using Nat.mul_le_mul_left a (show b+1 ≤ c from h)
  have nz : (one a).natAbs + (two a).natAbs + (three a).natAbs ≠ 0 := by
    intro hh
    simp only [Nat.add_eq_zero_iff] at hh
    simp [hh.1.1,hh.1.2,hh.2] at ha
  have := mul (one a).natAbs _ _ h₁
  have := mul (two a).natAbs _ _ h₂
  have := mul (three a).natAbs _ _ h₃
  omega

end Size

end BoxMoments.Projection
