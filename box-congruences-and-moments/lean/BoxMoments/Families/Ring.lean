module

public import BoxMoments.Families.Geometric

/-!
# A small affine presentation

The support coordinates may be indexed in any universe. Use the small
copy of the quotient so that its spectrum and the fixed projective pair
live in the same category of schemes.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Families

open Asymptotic Geometry LocalHeights Birational

variable {S : Scale} {ι κ : Type*} {r : ℕ} (V : Fibre S ι) (P : Parameters S)

structure Model (V : Fibre S ι) (P : Parameters S) (r : ℕ) (κ : Type*) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  A : Presentation R (P.Variables r ι κ)
  kernel : RingHom.ker A.q = relations V P r κ

attribute [instance] Model.ring Model.domain

def model [Finite ι] (r : ℕ) (κ : Type*) [Finite κ] : Model V P r κ := by
  let I := relations V P r κ
  let B := MvPolynomial (P.Variables r ι κ) ℚ ⧸ I
  let e : Shrink.{0} B ≃+* B := Shrink.ringEquiv B
  refine {
    R := Shrink.{0} B
    A := ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),
      e.symm.surjective.comp Ideal.Quotient.mk_surjective⟩
    kernel := ?_ }
  ext p
  change e.symm (Ideal.Quotient.mk I p) = 0 ↔ p ∈ I
  rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

namespace Model

variable {V P} (M : Model V P r κ)

theorem vanishes (p : MvPolynomial (P.Variables r ι κ) ℚ) :
    M.A.q p = 0 ↔ p ∈ relations V P r κ := by
  rw [← M.kernel,RingHom.mem_ker]

theorem lives (p : MvPolynomial (P.Variables r ι κ) ℤ) :
    M.A.poly p ≠ 0 ↔ survives V (map S.reduce (integralize P p)) := by
  rw [← integral_test,← M.vanishes]
  rfl

theorem exists_map {z : P.Variables r ι κ → ℤ}
    (hz : relations V P r κ ≤ RingHom.ker (eval (fun j => (z j:ℚ)))) :
    ∃ f : M.R →+* ℚ, M.A.Represents f z := by
  let g := eval (fun j => (z j:ℚ))
  let e := RingHom.quotientKerEquivOfSurjective M.A.onto
  have he : RingHom.ker M.A.q ≤ RingHom.ker g := by rwa [M.kernel]
  let a := Ideal.Quotient.lift _ g (fun _ hp => RingHom.mem_ker.mp (he hp))
  refine ⟨a.comp e.symm.toRingHom,fun j => ?_⟩
  have hh : e (Ideal.Quotient.mk _ (X j)) = M.A.q (X j) := rfl
  change a (e.symm (M.A.q (X j))) = _
  rw [← hh,e.symm_apply_apply]
  change eval (fun k => (z k:ℚ)) (X j) = _
  rw [eval_X]

end Model

end BoxMoments.Families
