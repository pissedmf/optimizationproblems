module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic

/-!
# The numerical height inequality

This interface forgets geometry. A realization of the paper's hypothesis (V)
has rational points off the boundary, the filter of dense opens, and the three
displayed height functions. No claim that an arbitrary datum comes from a
variety is implicit in the definition. The predicate on data in the reduction
must be instantiated with an appropriate class of models.
-/

@[expose] public section

namespace ModularHyperbolas

/-- Pointwise data used in the truncated inequality of Section 2.1.
An eventual property holds on the rational points of some allowed open. -/
structure HeightDatum where
  Point : Type
  generic : Filter Point
  logCanonical : Point → ℝ
  truncated : Point → ℝ
  ample : Point → ℝ

/-- The numerical part of (V) for each specified fixed model. No uniformity of
the exceptional set or additive constant across models is required. -/
def TruncatedInequality (models : HeightDatum → Prop) : Prop :=
  ∀ Y, models Y → ∀ η : ℚ, 0 < η → ∃ C : ℝ,
    ∀ᶠ y in Y.generic, Y.logCanonical y ≤ Y.truncated y + (η : ℝ) * Y.ample y + C

end ModularHyperbolas
