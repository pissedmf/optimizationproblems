module

public import BoxMoments.Periods.Axes
public import BoxMoments.Patches.Product

/-!
# The three equations attached to a period frame
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods.Frame

variable {S : Frame}

structure System (S : Frame) where
  prime : S.F.Prime
  odd : S.F ≠ 2
  lower : S.F ∣ S.T
  upper : S.T ∣ S.F^2
  C : ℤ
  unit : IsUnit (C : ZMod S.F)
  left : Edge S.L
  right : Edge S.R

namespace System

variable (J : System S) (D : Axes) {p : ℕ}

theorem only (h : System S) (hp : p.Prime) (hd : p ∣ S.T*S.F) : p = S.F := by
  apply (Nat.prime_dvd_prime_iff_eq hp h.prime).mp
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact hp.dvd_of_dvd_pow (hd.trans h.upper)
  exact hd

theorem to_prime {A : ℤ} (h : IsUnit (A : ZMod S.T)) (hd : p ∣ S.T) :
    IsUnit (A : ZMod p) := by
  simpa only [map_intCast] using h.map (ZMod.castHom hd (ZMod p))

def core : Edge (S.T*S.F) where
  A := S.A
  B := S.B
  C := (S.T:ℤ)*J.C
  regular := by
    intro p hp hd
    obtain rfl := J.only hp hd
    refine ⟨to_prime S.first J.lower,to_prime S.second J.lower,?_⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_mul_of_dvd_left (Nat.cast_dvd_cast J.lower) _)

variable {R : Type*} [CommRing R]

def Solves (x y w : R) :=
  J.core.Solves x y ∧ J.left.Solves x w ∧ J.right.Solves y w

theorem Solves.map {K : Type*} [CommRing K] {x y w : R} (f : R →+* K)
    {J : System S} (h : J.Solves x y w) :
    J.Solves (f x) (f y) (f w) :=
  ⟨h.1.map f,h.2.1.map f,h.2.2.map f⟩

open Patch

def mid (S : Frame) (D : Axes) := cut S.T (S.middle D.a D.b)

theorem mid_dvd : mid S D ∣ S.T*S.F :=
  (cut_dvd _ _).trans (dvd_mul_right _ _)

theorem mid_pos : 0 < mid S D :=
  Nat.pos_of_dvd_of_pos (cut_dvd _ _) S.ht

theorem annihilates (hd : p ∣ mid S D) :
    (S.A:ZMod p)*D.a+S.B*D.b = 0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((Int.ofNat_dvd.mpr hd).trans (cut_int _ _))
  simpa only [middle,Int.cast_add,Int.cast_mul] using h

theorem reg (hp : p.Prime) (hd : p ∣ mid S D) (z : ℤ × ℤ) :
    RegularAt p (J.core.radial D.c D.d) z := by
  have hi := hd.trans (mid_dvd D)
  let : Fact p.Prime := ⟨hp⟩
  exact J.core.radial_regular hp hi _ _
    (D.transverse (J.core.regular p hp hi).1.ne_zero (annihilates D hd)) z

def tests : TestList := [(J.core.radial D.c D.d,mid S D),
  (J.left.lateral D.c,cut S.L D.a),(J.right.lateral D.d,cut S.R D.b)]

end System

end BoxMoments.Periods.Frame
