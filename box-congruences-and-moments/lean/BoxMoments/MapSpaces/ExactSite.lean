module

public import BoxMoments.MapSpaces.ExactMarks

/-!
# Exact sites selected on the amplified curve

The nonzero test is the same integer polynomial used to prepare the
open before choosing the number of copies. Rigidity over arbitrary
fields therefore applies directly to the residue maps.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces.Exact.Marks

open Poles Dimension Deformations Families

variable {Z ι J : Type*} [Fintype ι] [Fintype J] {b r K n : ℕ}
    {S : Source} {U : Original S Z ι r} {a : Fin b → Z}
    {w : Expression b ι} {j : Fin r} (L : Marks U a w K n j)
    (Q : J → Expression b ι)

def element (l : Fin b) : ringAt U.C L.q :=
  ⟨c U a n l,fun p => regular U.C _ (L.shared l p)
    (U.powers (U.base (a l)) (Original.positive S n))⟩

def setup : Setup U.C (H U n j) L.q (MvPolynomial (Fin b) ℤ) where
  φ := coeffs L.element
  avoids := L.site
  x := x U n j
  bounded i := U.powers (U.bounded j i) (Original.positive S n)

theorem coefficients :
    (inclusion U.C L.q).comp L.setup.φ = coeffs (c U a n) :=
  map_coeffs (inclusion U.C L.q) L.element

abbrev system := data U.T (U.lifted (Original.exponent S n) j) L.setup Q

theorem free (h : test (U.z ∘ a) (U.x j) w ≠ 0)
    (hr : ∀ (b' : MvPolynomial (Fin b) ℤ →+* S.k) (y : ι → S.k),
      eval₂Hom b' y w ≠ 0 → Rigid Q K b' y) :
    (L.system Q).free K := by
  apply Exact.free _ _ _ _ w _ _ hr
  · rw [L.coefficients]
    exact survives U a w n j h
  intro p
  rw [L.coefficients]
  exact L.active p

theorem solution (Y : ι → S.F) (hY : ∀ i, U.C.bounded (H U n j i) (Y i))
    (h : ∀ l, test (c U a n) Y (Q l) = 0) :
    pack ((U.lifted (Original.exponent S n) j).vector Y) ∈ (L.system Q).locus := by
  apply Exact.image _ _ _ _ _ hY
  rw [L.coefficients]
  exact h

end BoxMoments.MapSpaces.Exact.Marks
