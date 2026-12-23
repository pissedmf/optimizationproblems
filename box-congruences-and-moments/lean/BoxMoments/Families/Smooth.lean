module

public import BoxMoments.Families.Generic
public import BoxMoments.Families.Exact

/-!
# Preparing the one-site smooth open

Include the equation defining this open among the parameters before
forming powers. For identities, intersect it with the path-free chart.
-/

@[expose] public section

noncomputable section

open Algebra MvPolynomial PrimeSpectrum

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights

variable {ι : Type*} {S : Scale} (V : Fibre S ι)

def image (w : MvPolynomial ι S.source) : FibreRing V :=
  Ideal.Quotient.mk V.ideal (MvPolynomial.map S.reduce w)

def smoothOn (w : MvPolynomial ι S.source) : Prop :=
  ↑(basicOpen (image V w)) ⊆ smoothLocus S.ground (FibreRing V)

theorem smooth_open [Finite ι] :
    ∃ w : MvPolynomial ι S.source, MvPolynomial.map S.reduce w ∉ V.ideal ∧ smoothOn V w := by
  have : V.ideal.IsPrime := V.prime
  obtain ⟨a,ha,hu⟩ := exists_smooth S.ground (FibreRing V)
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (I := V.ideal) a
  obtain ⟨d,hd,w,hw⟩ := Scale.polynomial p
  have he : image V w = a * Ideal.Quotient.mk V.ideal (C (S.reduce d)) := by
    rw [image,hw,mul_comm _ p,_root_.map_mul,hp]
  refine ⟨w,?_,?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    change image V w ≠ 0
    rw [he]
    exact mul_ne_zero ha (((isUnit_iff_ne_zero.mpr hd).map C).map (Ideal.Quotient.mk V.ideal)).ne_zero
  intro x hx
  rw [he] at hx
  exact hu (basicOpen_mul_le_left _ _ hx)

structure Patch (V : Fibre S ι) where
  E : Encoding V
  w : Expression E.P.k ι
  active : MvPolynomial.map S.reduce (specializeBase E.P w) ∉ V.ideal
  smooth : smoothOn V (specializeBase E.P w)
  d : ℕ
  dimension : ringKrullDim (FibreRing V) = d

theorem prepare [Finite ι] : Nonempty (Patch V) := by
  obtain ⟨w,hw,hs⟩ := smooth_open V
  obtain ⟨E,q,hq⟩ := encode_with V w
  obtain ⟨d,hd,_⟩ := dimension V
  exact ⟨E,q,by rwa [hq],by rwa [hq],d,hd⟩

namespace Patch

variable {V} (D : Patch V)

theorem positive : 1 ≤ D.d := Families.positive V D.dimension

def shrink (f : Expression D.E.P.k ι)
    (hf : MvPolynomial.map S.reduce (specializeBase D.E.P f) ∉ V.ideal) : Patch V where
  E := D.E
  w := D.w * f
  active := by
    rw [_root_.map_mul,_root_.map_mul]
    exact fun he => (V.prime.mem_or_mem he).elim D.active hf
  smooth := by
    intro x hx
    rw [image,_root_.map_mul,_root_.map_mul,_root_.map_mul] at hx
    exact D.smooth (basicOpen_mul_le_left _ _ hx)
  d := D.d
  dimension := D.dimension

variable [Fintype ι] {K : ℕ}

def avoids (K : ℕ) : Prop :=
  ∃ C : Certificate D.E K, C.w ∣ D.w

theorem exact_open (h : PathGeometry.Free V K) : ∃ D : Patch V, D.avoids K := by
  obtain ⟨D⟩ := prepare V
  obtain ⟨C⟩ := certificate D.E h
  exact ⟨D.shrink C.w C.survives,C,dvd_mul_left _ _⟩

theorem rigid (h : D.avoids K) {L : Type*} [Field L]
    (a : MvPolynomial (Fin D.E.P.k) ℤ →+* L) (x : ι → L)
    (hx : eval₂Hom a x D.w ≠ 0) : Rigid D.E.equation K a x := by
  obtain ⟨C,hC⟩ := h
  exact C.rigid a x (ne_zero_of_dvd_ne_zero hx (map_dvd _ hC))

end Patch

end BoxMoments.Families
