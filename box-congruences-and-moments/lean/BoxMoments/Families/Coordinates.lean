module

public import BoxMoments.Families.Transfer
public import BoxMoments.Birational.Spread

/-!
# The parameter point and its affine coordinates

Freeze only the shared integral germs. The other coordinates remain
indeterminates, separated into copies of the support and a free grid.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families

open Asymptotic Geometry Support LocalHeights

variable {S : Scale} (P : Parameters S) {ι κ A R : Type*} {r : ℕ}

abbrev Blocks (r : ℕ) (ι κ : Type*) := Variables (Fin r) ι κ

def put (b : Fin P.k → A) (x : Fin r → ι → A) (c : κ → A) : P.Variables r ι κ → A :=
  Sum.elim (Sum.elim b c) (fun j => x j.1 j.2)

def fixed := S.reduce ∘ P.a

def tuple (x : Fin r → ι → S.ground) (c : κ → S.ground) := put P (fixed P) x c

variable [CommRing A] [CommRing R]

def freeze (a : R →+* A) (b : Fin P.k → A) :
    MvPolynomial (P.Variables r ι κ) R →+* MvPolynomial (Blocks r ι κ) A :=
  eval₂Hom (C.comp a) (put P (C ∘ b) (fun j i => X (.inl (j,i))) (fun l => X (.inr l)))

theorem read_freeze (a : R →+* A) (b : Fin P.k → A)
    (x : Fin r → ι → A) (c : κ → A) (p : MvPolynomial (P.Variables r ι κ) R) :
    atTuple (freeze P a b p) x c = eval₂Hom a (put P b x c) p := by
  suffices he : (eval (assemble x c)).comp (freeze P a b) = eval₂Hom a (put P b x c) from
    DFunLike.congr_fun he p
  apply ringHom_ext
  · intro z
    simp [freeze]
  rintro (j|j)
  · cases j <;> simp [freeze,put,assemble]
  simp [freeze,put,assemble]

def integralize : MvPolynomial (P.Variables r ι κ) ℤ →+* MvPolynomial (Blocks r ι κ) S.source :=
  freeze P (Int.castRingHom _) P.a

theorem read_integral (a : S.source →+* A) (x : Fin r → ι → A) (c : κ → A)
    (p : MvPolynomial (P.Variables r ι κ) ℤ) :
    atTuple (map a (integralize P p)) x c =
      eval₂Hom (Int.castRingHom A) (put P (a ∘ P.a) x c) p := by
  suffices he : (map a).comp (integralize P) = freeze P (Int.castRingHom A) (a ∘ P.a)
      (ι := ι) (κ := κ) (r := r) by
    rw [← RingHom.comp_apply,he,read_freeze]
  apply ringHom_ext
  · intro z
    simp [integralize,freeze]
  rintro (j|j)
  · cases j <;> simp [integralize,freeze,put]
  simp [integralize,freeze,put]

theorem specialize_integral (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ)
    (p : MvPolynomial (P.Variables r ι κ) ℤ) :
    atTuple (specialize (integralize P p) i) x c = eval (P.coordinates i x c) p := by
  rw [specialize,read_integral,show Int.castRingHom ℤ = RingHom.id ℤ by exact Subsingleton.elim _ _]
  rfl

end BoxMoments.Families
