module

public import BoxMoments.MapSpaces.Exact
public import BoxMoments.Families.Parameters

/-!
# Keeping the exact open at powers of Frobenius

A test defined over the integers survives at the generic point of
every amplified map. The product formula then supplies enough regular
marks for the jet bound, on the same open, at each individual site.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.MapSpaces.Exact

open Poles Dimension Deformations Families

variable {Z ι L R : Type*} [CommRing L] [CommRing R]
    {b r : ℕ} {S : Source} {U : Original S Z ι r}

def coeffs (c : Fin b → L) := eval₂Hom (Int.castRingHom L) c

def test (c : Fin b → L) (x : ι → L) := eval₂Hom (coeffs c) x

theorem map_coeffs (φ : L →+* R) (c : Fin b → L) :
    φ.comp (coeffs c) = coeffs (fun i => φ (c i)) := by
  ext i <;> simp [coeffs]

theorem map_test (φ : L →+* R) (c : Fin b → L) (x : ι → L) (w : Expression b ι) :
    φ (test c x w) = test (fun i => φ (c i)) (fun i => φ (x i)) w := by
  rw [test,map_eval₂Hom,map_coeffs]
  rfl

variable (U) (a : Fin b → Z) (w : Expression b ι) (n : ℕ) (j : Fin r)

def c (l : Fin b) := U.z (a l) ^ Original.exponent S n

def x (i : ι) := U.x j i ^ Original.exponent S n

def openTest := test (c U a n) (x U n j) w

theorem survives (h : test (U.z ∘ a) (U.x j) w ≠ 0) : openTest U a w n j ≠ 0 := by
  let φ := iterateFrobenius S.F S.p (S.b*n)
  have he : φ (test (U.z ∘ a) (U.x j) w) = openTest U a w n j := by
    rw [map_test]
    simp only [φ,iterateFrobenius_def,Function.comp_apply]
    rfl
  rw [← he]
  exact (map_ne_zero_iff φ φ.injective).mpr h

abbrev H (i : ι) := Original.exponent S n • U.H j i

variable [Fintype ι]

def count (K : ℕ) := (∑ i, Curve.degree (H U n j i)) / K + 1

structure Marks (U : Original S Z ι r) (a : Fin b → Z) (w : Expression b ι)
    (K n : ℕ) (j : Fin r) where
  q : Fin (count U n j K) ↪ S.α
  site : ∀ i p, H U n j i (q p) = 0
  shared : ∀ l p, (Original.exponent S n • U.B (a l)) (q p) = 0
  active : ∀ p, (U.C.place (q p)).ord (openTest U a w n j) ≤ 0

theorem pick (K : ℕ) (h : test (U.z ∘ a) (U.x j) w ≠ 0) :
    Nonempty (Marks U a w K n j) := by
  let _ := U.infinite
  let D := Sum.elim (H U n j) (fun l => Original.exponent S n • U.B (a l))
  obtain ⟨q,hq,ha⟩ := choose_marks (C := U.C) D (survives U a w n j h) (count U n j K)
  exact ⟨⟨q,fun i => hq (.inl i),fun l => hq (.inr l),ha⟩⟩

end BoxMoments.MapSpaces.Exact
