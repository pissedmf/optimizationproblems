module

public import BoxMoments.Birational.Inverse
public import BoxMoments.Birational.Restrict
public import BoxMoments.LocalHeights.Boundary

/-!
# Specializing a spread of coordinate maps

On the common open the coordinates are rational functions. A rational
number reduces to infinity precisely at primes dividing its reduced
denominator. The spread condition is about all rational points of the
chart and uses no integrality assumption.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Birational

open Geometry Sections LocalHeights

variable {R : Type} [CommRing R] {Y : FixedPair} {J Ω σ : Type*}
  {U : Birational.Chart Y R} {x : J → R}

structure Spread (U : Birational.Chart Y R) (x : J → R) where
  bad : Finset ℕ
  poles : ∀ f : U.Point, ∀ p ∈ Y.contacts (U.point f), p ∉ bad →
    ∃ j, p ∣ (f.val (x j)).den

namespace Spread

variable (D : Spread U x)

theorem integral (f : U.Point) (z : J → ℤ) (h : ∀ j, f.val (x j) = z j) :
    Y.contacts (U.point f) ⊆ D.bad := by
  intro p hp
  by_contra he
  obtain ⟨j,hj⟩ := D.poles f p hp he
  rw [h,Rat.den_intCast] at hj
  exact (Y.prime _ p hp).not_dvd_one hj

def boundary (u : Ω → U.Point) (z : Ω → J → ℤ)
    (h : ∀ w j, (u w).val (x j) = z w j) :
    Boundary z (fun w => Y.datum.count (U.point (u w))) where
  bad := D.bad
  contacts w := Y.contacts (U.point (u w))
  count _ := rfl
  prime _ := Y.prime _
  reduces w p hp _ j :=
    letI : Fact p.Prime := ⟨hp⟩
    ⟨z w j,1,Or.inr one_ne_zero,(mul_one _).symm⟩
  union w _ hw hh := (hh (D.integral (u w) (z w) (h w) hw)).elim

end Spread

/-- A projective embedding in an affine trivialization. The comparison
only records a change of metric for its hyperplane bundle. -/
structure Embedding (U : Birational.Chart Y R) (metric : Y.datum.Point → Frame) where
  m : ℕ
  b : Fin (m+1) → U.A
  generate : ∀ f : U.Point, ∃ j, U.read f (b j) ≠ 0
  compare : Equivalent (metric ∘ U.point)
    (fun f => primitive (Height.logHeight (fun j => U.read f (b j))))

theorem Embedding.inverse {metric : Y.datum.Point → Frame} (E : Embedding U metric)
    (P : Presentation R σ) :
    ∃ p : Fin (E.m+1) → MvPolynomial σ ℤ, ∀ (u : Ω → U.Point) (z : Ω → σ → ℤ),
      (∀ w, P.Represents (u w).val (z w)) →
      (∀ w, ∃ j, MvPolynomial.eval (z w) (p j) ≠ 0) ∧
      Nonempty (Equivalent (fun w => metric (U.point (u w)))
        (fun w => primitive (Metrics.projective (fun j => MvPolynomial.eval (z w) (p j))))) := by
  obtain ⟨p,hp⟩ := P.inverse U E.b E.generate
  refine ⟨p,fun u z hz => ⟨fun w => (hp _ _ (hz w)).1,?_⟩⟩
  have he := funext fun w => (hp _ _ (hz w)).2
  have h := E.compare.along u
  change Equivalent _ (primitive ∘ fun w => Height.logHeight (fun j => U.read (u w) (E.b j))) at h
  rw [he] at h
  exact ⟨h⟩

end BoxMoments.Birational
