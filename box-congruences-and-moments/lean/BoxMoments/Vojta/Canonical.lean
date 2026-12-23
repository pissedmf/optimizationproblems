module

public import BoxMoments.Vojta.Specialization

/-!
# Reading a fixed pair directly from the upstream counting model

The input here is a geometric variety, the upstream compactification data,
a choice of Weil heights, and finiteness of boundary reduction along
each interior section. No function of contacts or bound comparing two
counting functions needs to be supplied. We construct the set of rational
primes, prove the exact count when none are removed, and allow an arbitrary
extra finite omission in the fixed-pair inequality.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Finset
open scoped Classical

namespace BoxMoments.Vojta

open Geometry

local instance : NumberField ground := NumberField.of_module_finite ℚ ground

structure Choices where
  X : Scheme.{0}
  π : X ⟶ rationalBase
  smooth : Smooth π
  proper : IsProper π
  projective : ∃ n, ∃ f : X ⟶ projectiveSpace n, IsClosedImmersion f
  integral : IsIntegral X
  geometric : GeometricallyIntegral π
  D : X.IdealSheafData
  crossings : HasNormalCrossings D
  properBoundary : (D.support : Set X) ≠ Set.univ
  A : X.Modules
  line : IsLine A
  big : Big π A
  M : CountingModel π
  hK : AlgPt π → ℝ
  hA : AlgPt π → ℝ
  canonical : Weil (logCanonicalBundle π D) hK
  ample : Weil A hA

namespace Choices

variable (B : Choices)

abbrev Point := InteriorPoint B.π B.D.support

def base (x : B.Point) (F : Type) [Field F] [Algebra ℚ F] : Pt B.π F :=
  ⟨spMap (algebraMap ℚ F) ≫ x.val, by rw [Category.assoc, x.property.1, Category.comp_id]⟩

def hits (x : B.Point) : Set (Primes ground) := {w | Hit B.M B.D.support (B.base x ground) w}

def FiniteReduction : Prop := ∀ x : B.Point, (B.hits x).Finite

variable (hf : B.FiniteReduction)

def primes (x : B.Point) (hf : B.FiniteReduction) : Finset ℕ :=
  (hf x).toFinset.map (normLabel degree)

theorem mem (x : B.Point) (p : ℕ) :
    p ∈ B.primes x hf ↔
      ∃ w, Hit B.M B.D.support (B.base x ground) w ∧ w.asIdeal.absNorm = p := by
  rw [primes, mem_map]
  simp only [Set.Finite.mem_toFinset]
  rfl

theorem prime (x : B.Point) (p : ℕ) (h : p ∈ B.primes x hf) : p.Prime := by
  obtain ⟨w,_,rfl⟩ := (B.mem hf x p).mp h
  exact norm_prime degree w

def pair (hf : B.FiniteReduction) (S : Finset ℕ) : FixedPair where
  X := B.X
  π := B.π
  smooth := B.smooth
  proper := B.proper
  projective := B.projective
  integral := B.integral
  geometric := B.geometric
  D := B.D.support
  closed := B.D.support.isClosed
  properBoundary := B.properBoundary
  omitted := S
  contacts x := B.primes x hf \ S
  prime x p hp := B.prime hf x p (mem_sdiff.mp hp).1
  outside _ := sdiff_disjoint
  hKD x := B.hK (B.base x (AlgebraicClosure ℚ))
  hA x := B.hA (B.base x (AlgebraicClosure ℚ))

theorem exact_count (x : B.Point) :
    (B.pair hf ∅).count x = count B.M B.D.support (B.base x ground) := by
  rw [count_eq degree _ _ _ (B.primes x hf) (fun w h => (B.mem hf _ _).mpr ⟨w,h,rfl⟩)]
  change (∑ p ∈ B.primes x hf \ ∅, Real.log (p : ℝ)) = _
  rw [sdiff_empty,filter_true_of_mem (fun p h => (B.mem hf x p).mp h)]

def present (hf : B.FiniteReduction) (S : Finset ℕ) : Presentation (B.pair hf S) where
  D := B.D
  boundary := rfl
  crossings := B.crossings
  A := B.A
  line := B.line
  big := B.big
  M := B.M
  hK := B.hK
  hA := B.hA
  canonical := B.canonical
  ample := B.ample
  boundK := 0
  boundA := 0
  compareK _ := by exact abs_sub_le_iff.mpr ⟨by simp [pair,base,Vojta.geometric,extend],
    by simp [pair,base,Vojta.geometric,extend]⟩
  compareA _ := by exact abs_sub_le_iff.mpr ⟨by simp [pair,base,Vojta.geometric,extend],
    by simp [pair,base,Vojta.geometric,extend]⟩
  exceptional := S
  contact x w h hs := mem_sdiff.mpr ⟨(B.mem hf x _).mpr ⟨w,h,rfl⟩,hs⟩

theorem compatible_pair (S : Finset ℕ) : compatible (B.pair hf S) := ⟨B.present hf S⟩

theorem fixed (v : TruncatedHeightInequality) (S : Finset ℕ) : (B.pair hf S).inequality :=
  fixed_pairs v _ (B.compatible_pair hf S)

end Choices
end BoxMoments.Vojta
