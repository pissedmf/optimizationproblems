module

public import BoxMoments.Vojta.Count
public import Mathlib.Tactic.Linarith

/-!
# Specializing the external truncated inequality to the fixed-pair interface

The proof takes OpenAI's bounded-degree statement as an argument. A
geometric model supplies a normal crossings divisor, a big line bundle,
two actual Weil heights and the model for reductions. No inequality on
points, or existence of an exceptional set, is a field of this record.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField OAI.NumberTheory.Vojta Finset

namespace BoxMoments.Vojta

open Geometry

local instance : NumberField ground := NumberField.of_module_finite ℚ ground

/-- The data relating an arithmetic model to its choices of Weil heights
and good primes. The height representatives may differ by bounded functions.
At good primes only the inclusion of upstream contacts is needed. -/
structure Presentation (Y : FixedPair) where
  D : Y.X.IdealSheafData
  boundary : (D.support : Set Y.X) = Y.D
  crossings : HasNormalCrossings D
  A : Y.X.Modules
  line : IsLine A
  big : Big Y.π A
  M : CountingModel Y.π
  hK : AlgPt Y.π → ℝ
  hA : AlgPt Y.π → ℝ
  canonical : Weil (logCanonicalBundle Y.π D) hK
  ample : Weil A hA
  boundK : ℝ
  boundA : ℝ
  compareK : ∀ x, |Y.hKD x - hK (geometric (Y := Y) x)| ≤ boundK
  compareA : ∀ x, |Y.hA x - hA (geometric (Y := Y) x)| ≤ boundA
  exceptional : Finset ℕ
  contact : ∀ x w, Hit M Y.D (extend (Y := Y) x ground) w →
    w.asIdeal.absNorm ∉ exceptional → w.asIdeal.absNorm ∈ Y.contacts x

/-- The fixed-pair estimate for an arbitrary set of compatible choices. -/
theorem specialize (v : TruncatedHeightInequality) (Y : FixedPair) (P : Presentation Y) :
    Y.inequality := by
  let : Smooth Y.π := Y.smooth
  let : IsProper Y.π := Y.proper
  let : IsIntegral Y.X := Y.integral
  intro η hη
  have he : 0 < (η : ℝ) := by exact_mod_cast hη
  obtain ⟨Z, hz, hp, _, h⟩ :=
    v Y.X Y.π P.D P.crossings P.A P.line P.big P.M 1 le_rfl _ he
  obtain ⟨C, hc⟩ := h P.hK P.hA P.canonical P.ample
  let err : ℝ := ∑ p ∈ P.exceptional, Real.log p
  refine ⟨Z, hz, hp, C + err + P.boundK + η * P.boundA, ?_⟩
  intro x hx
  have hZ : supp (geometric (Y := Y) x).val ∉ Z := by rwa [support]
  have main := hc _ (definitionField (Y := Y) x) hZ degree.le
  change P.hK (geometric (Y := Y) x) ≤ normalizedLogDiscriminant ground +
    count P.M P.D.support (extend (Y := Y) x ground) + (η : ℝ) *
      P.hA (geometric (Y := Y) x) + C at main
  rw [discr_zero, zero_add, P.boundary] at main
  have count_bound : count P.M Y.D (extend (Y := Y) x ground) ≤ Y.count x + err :=
    count_le degree P.M Y.D _ _ _ (P.contact x)
  have hk := (abs_le.mp (P.compareK x)).2
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (P.compareA x)).1 he.le
  linarith only [main, count_bound, hk, ha]

/-- A concrete class of pairs to use in all the counting theorems. -/
def compatible (Y : FixedPair) : Prop := Nonempty (Presentation Y)

theorem fixed_pairs (v : TruncatedHeightInequality) :
    ∀ Y : FixedPair, compatible Y → Y.inequality := by
  rintro Y ⟨P⟩
  exact specialize v Y P

end BoxMoments.Vojta
