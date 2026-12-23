module

public import BoxMoments.Birational.Space

/-!
# Geometric inputs for a resolved affine presentation

The resolution hypothesis here is uniform in the dimension, the list of
polynomials, and the choice of smooth Jacobian chart. Its data are a
birational open on a fixed pair, local coordinates at divisors, spreading,
and the height machine. In particular the hypothesis specifies neither
a lower bound on the canonical height nor a polynomial inverse.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Birational

open Geometry Discrepancy LocalHeights Sections

variable {σ I : Type} [Fintype σ] {n : ℕ} {pairs : FixedPair → Prop}
  {F : Equations σ n}

structure Volume (σ I : Type) [Fintype σ] (n : ℕ) where
  prime : I → Prime
  exceptional : I → Bool
  poles : ∀ i, σ → Pole (prime i)
  J : ∀ i, (prime i).K
  localForm : ∀ i, Discrepancy.Chart (prime i) n (exceptional i) (J i)
  kd : I → ℤ
  reads : ∀ i, (prime i).v (J i * ∏ j, (poles i j).multiplier) = ↑(kd i)

namespace Volume

variable (V : Volume σ I n)

def pole (j : σ) (i : I) := (V.poles i j).degree

def centre (i : I) := multiplicity (V.exceptional i)

theorem divisor : -(∑ j, V.pole j) + n • V.centre ≤ V.kd := by
  intro i
  rw [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
  exact Pole.canonical (V.poles i) (V.localForm i) _ (V.reads i)

end Volume

/-- Smooth coordinates and standard geometric operations, for one
resolution of an arbitrary affine presentation. -/
structure Resolution (pairs : FixedPair → Prop) (F : Equations σ n) where
  Y : FixedPair
  allowed : pairs Y
  U : Space Y σ
  spread : Spread U X
  ample : Y.datum.Point → Frame
  measuredA : ∀ y, Sections.total (ample y) = Y.hA y
  embedding : Embedding U ample
  size : ℕ
  V : Volume σ (Fin size) n
  T : Theory U.domain (Fin size)
  metric : U.domain → Frame
  reads : ∀ z, Sections.total (metric z) = Y.hKD (U.lifted z)
  canonical : T.represents V.kd metric
  poles : ∀ j, T.represents (V.pole j)
    (fun z => primitive (Height.logHeight₁ ((U.lift z).val (X j))))
  E : Section U.domain
  exceptional : T.represents V.centre E.frame
  ideal : Generators E (fun p z => enters F p z.val) (fun z => values F z.val)

/-- General characteristic-zero resolution, with the ordinary blowup
preserved over the smooth open and the conventional metric data there.
The ideal must not vanish identically. -/
def SmoothBlowups (pairs : FixedPair → Prop) : Prop :=
  ∀ (σ : Type) [Fintype σ] (n : ℕ), 1 ≤ n → ∀ F : Equations σ n,
    (∃ i, rational (F i) ≠ 0) → Nonempty (Resolution pairs F)

end BoxMoments.Birational
