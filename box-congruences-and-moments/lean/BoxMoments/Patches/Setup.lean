module

public import BoxMoments.Patches.Ratio
public import BoxMoments.Arithmetic.Conductor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Planar congruences and the integral-patch input

This is the integral version of Lemma 9.2. AdicTests.Applications
derives the version for arbitrary local coefficients. Extra tests
here are divisibilities of integral polynomial values at primes of N.
Their exponents are unrestricted. The output remembers the integer
parameters, the base point and the full coefficientwise congruences.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Patch

abbrev Form := MvPolynomial (Fin 2) ℤ

def substitute {A : Type*} [CommRing A] (x y : A) : Form →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) ![x, y]

@[simp] theorem substitute_first {A : Type*} [CommRing A] (x y : A) :
    substitute x y (MvPolynomial.X 0) = x := by
  rw [substitute, MvPolynomial.eval₂Hom_X']
  rfl

@[simp] theorem substitute_second {A : Type*} [CommRing A] (x y : A) :
    substitute x y (MvPolynomial.X 1) = y := by
  rw [substitute, MvPolynomial.eval₂Hom_X']
  rfl

@[simp] theorem substitute_C {A : Type*} [CommRing A] (x y : A) (z : ℤ) :
    substitute x y (MvPolynomial.C z) = (z : A) := by
  rw [substitute, MvPolynomial.eval₂Hom_C]
  rfl

def satisfies (N : ℕ) (G : Form) (z : ℤ × ℤ) :=
  substitute (z.1 : ZMod N) (z.2 : ZMod N) G = 0

def smooth (N : ℕ) (G : Form) (z : ℤ × ℤ) :=
  ∀ p : ℕ, p.Prime → p ∣ N → ∃ i : Fin 2,
    substitute (z.1 : ZMod p) (z.2 : ZMod p) (MvPolynomial.pderiv i G) ≠ 0

open Polynomial

def identityMod (N : ℕ) (G : Form) (P Q : ℤ[X]) :=
  substitute (reduce N P) (reduce N Q) G = 0

/-- Finite input data for one planar problem. A test (F,e) at p means
that the value of F vanishes modulo p^e. -/
structure Problem where
  N : ℕ
  G : Form
  a : ℤ
  b : ℤ
  H : ℕ
  K : ℕ
  E : Finset (ℤ × ℤ)
  tests : ℕ → List (Form × ℕ)

namespace Problem

variable (B : Problem)

structure Valid (d : ℕ) (γ : ℝ) : Prop where
  large : 1 < B.N
  left : 0 < B.H
  right : 0 < B.K
  short : (B.H : ℝ) * B.K ≤ (B.N : ℝ)^(1-γ)
  degree : B.G.totalDegree ≤ d
  extra : ∀ p ∈ B.N.primeFactors, (B.tests p).length ≤ d ∧
    ∀ t ∈ B.tests p, t.1.totalDegree ≤ d
  sites : B.E ⊆ interval B.a B.H ×ˢ interval B.b B.K
  main : ∀ z ∈ B.E, satisfies B.N B.G z
  regular : ∀ z ∈ B.E, smooth B.N B.G z
  localTests : ∀ p ∈ B.N.primeFactors, ∀ t ∈ B.tests p, ∀ z ∈ B.E, satisfies (p^t.2) t.1 z

structure Piece (D A : ℕ) where
  P : ℤ[X]
  Q : ℤ[X]
  T : Finset ℤ
  origin : 0 ∈ T
  included : ∀ x ∈ T, param P Q x ∈ B.E
  distinct : Set.InjOn (param P Q) T
  first : Small (P - C (P.eval 0)) D (A * B.H)
  second : Small (Q - C (Q.eval 0)) D (A * B.K)
  main : identityMod B.N B.G P Q
  localTests : ∀ p ∈ B.N.primeFactors, ∀ t ∈ B.tests p, identityMod (p^t.2) t.1 P Q

end Problem

/-- The precise extraction hypothesis. Its two constants are uniform in
the box, the modulus, all coefficient lifts and the extra precisions. -/
def IntegralSupply (d : ℕ) : Prop :=
  ∀ γ α : ℝ, 0 < γ → 0 < α → ∃ D A N₀ : ℕ, ∀ B : Problem,
    N₀ ≤ B.N → B.Valid d γ → (B.N : ℝ)^α ≤ B.E.card →
    ∃ W : B.Piece D A, (B.N : ℝ)^(α/4) ≤ W.T.card

theorem restore {P : ℤ[X]} {D C₀ U : ℕ}
    (h : Small (P - C (P.eval 0)) D C₀) (hC : C₀ ≤ U) (h0 : (P.eval 0).natAbs ≤ U) :
    Small P D U := by
  have hi (i : ℕ) (hne : i ≠ 0) : P.coeff i = (P - C (P.eval 0)).coeff i := by
    rw [coeff_sub, coeff_C, ite_eq_right hne, sub_zero]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i he => ?_, fun i => ?_⟩
  · rw [hi i (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt he)
  · rcases eq_or_ne i 0 with rfl | hn
    · rwa [← coeff_zero_eq_eval_zero] at h0
    · rw [hi i hn]
      exact (h.coeff _).trans hC

end BoxMoments.Patch
