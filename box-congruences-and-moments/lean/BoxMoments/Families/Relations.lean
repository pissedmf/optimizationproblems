module

public import BoxMoments.Families.Coordinates

/-!
# The total space over the rational numbers

Its ideal consists of rational polynomials vanishing when the parameters
are read at the generic point of the base, each site belongs to the
given generic fibre and the free coordinates vary independently.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families

open Asymptotic Geometry Support LocalHeights

variable {S : Scale} {ι κ : Type*} {r : ℕ} (V : Fibre S ι) (P : Parameters S)

structure Tuple (V : Fibre S ι) (r : ℕ) (κ : Type*) where
  x : Fin r → ι → S.ground
  c : κ → S.ground
  site : ∀ j, x j ∈ zeros V.ideal

def read (z : Tuple V r κ) : MvPolynomial (P.Variables r ι κ) ℚ →+* S.ground :=
  eval₂Hom (algebraMap ℚ S.ground) (tuple P z.x z.c)

def relations (r : ℕ) (κ : Type*) : Ideal (MvPolynomial (P.Variables r ι κ) ℚ) :=
  RingHom.ker (RingHom.pi (read V P (r := r) (κ := κ)))

variable {p : MvPolynomial (P.Variables r ι κ) ℚ}

theorem mem : p ∈ relations V P r κ ↔ ∀ z : Tuple V r κ, read V P z p = 0 := by
  rw [relations,RingHom.mem_ker]
  exact funext_iff

theorem nonzero : p ∉ relations V P r κ ↔
    survives V (freeze P (algebraMap ℚ S.ground) (fixed P) p) := by
  rw [mem,not_forall]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z.x,z.c,z.site,by rw [read_freeze]; exact hz⟩
  rintro ⟨x,c,hx,hp⟩
  rw [read_freeze] at hp
  exact ⟨⟨x,c,hx⟩,hp⟩

instance prime : (relations V P r κ).IsPrime := by
  constructor
  · intro ht
    obtain ⟨x,hx⟩ := exists_site V
    let z : Tuple V r κ := ⟨fun _ => x,0,fun _ => hx⟩
    have h := (mem V P (p := 1) (κ := κ) (r := r)).mp (by rw [ht]; trivial) z
    rw [map_one] at h
    exact one_ne_zero h
  intro p q h
  by_contra! hn
  apply (nonzero V P).mpr _ h
  rw [_root_.map_mul]
  exact product V ((nonzero V P).mp hn.1) ((nonzero V P).mp hn.2)

theorem integral_test (p : MvPolynomial (P.Variables r ι κ) ℤ) :
    Birational.rational p ∉ relations V P r κ ↔
      survives V (map S.reduce (integralize P p)) := by
  rw [mem,not_forall]
  have he (z : Tuple V r κ) :
      read V P z (Birational.rational p) = atTuple (map S.reduce (integralize P p)) z.x z.c := by
    rw [read_integral,read,Birational.rational,coe_eval₂Hom,eval₂_map,
      show (algebraMap ℚ S.ground).comp (Int.castRingHom ℚ) = Int.castRingHom S.ground
        by exact Subsingleton.elim _ _]
    rfl
  simp only [he]
  exact ⟨fun ⟨z,hz⟩ => ⟨_,_,z.site,hz⟩,fun ⟨x,c,hx,h⟩ => ⟨⟨x,c,hx⟩,h⟩⟩

end BoxMoments.Families
