module

public import BoxMoments.Relative.Polarization
public import BoxMoments.LocalHeights.Evaluations
public import BoxMoments.Birational.Product

/-!
# Zero divisors and principalized sums of ideals

On a common principalization, the coefficient of an ideal sum at a
prime divisor is the smallest order of its generators. This file deals
with the resulting divisors and their metrizations. Evaluation on a
curve will require the ideal itself to be principalized.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Geometry LocalHeights Birational Sections

variable {J Ω W : Type*} {Y : FixedPair} {u : Ω → Y.datum.Point}
  {B : Polarization (Y := Y) u} {n : ℕ}

/-- The empty family is assigned zero for uniform indexing. -/
def minimum [Fintype J] (z : J → Div n) : Div n := by
  classical
  exact fun i => if h : (univ : Finset J).Nonempty then univ.inf' h (fun j => z j i) else 0

theorem minimum_le [Fintype J] (z : J → Div n) (j : J) : minimum z ≤ z j := by
  intro i
  rw [minimum,dite_eq_left (show (univ : Finset J).Nonempty from ⟨j,mem_univ j⟩)]
  exact inf'_le _ (mem_univ _)

theorem minimum_nonneg [Fintype J] {z : J → Div n} (h : ∀ j, 0 ≤ z j) :
    0 ≤ minimum z := by
  intro i
  rw [minimum]
  split
  · exact le_inf' _ _ (fun j _ => h j i)
  exact le_rfl

def residual (a b : Div n) : Div n := a - a ⊓ b

theorem residual_pos (a b : Div n) : 0 ≤ residual a b := sub_nonneg.mpr inf_le_left

theorem residual_at (a b : Div n) (i : Fin n) :
    residual a b i = max 0 (a i - b i) := by
  change a i - min (a i) (b i) = _
  omega

namespace Polarization

variable (B)

def canonical {a : Div B.n} (ha : 0 ≤ a) : Section Ω :=
  B.T.choose (B.pull a) (by simpa only [map_zero] using B.monotone ha)

theorem realizes {a : Div B.n} (ha : 0 ≤ a) :
    B.T.represents (B.pull a) (B.canonical ha).frame := B.T.canonical _ _

theorem good {a : Div B.n} (ha : 0 ≤ a) :
    B.Good (B.classes a) (B.canonical ha).frame := B.extend _ _ (B.realizes ha)

end Polarization

structure Zeros (B : Polarization (Y := Y) u) (f : Ω → J → ℤ) where
  Z : J → Div B.n
  effective : ∀ j, 0 ≤ Z j
  graph : ∀ j, B.T.represents (B.pull (Z j)) (fun z => zeroDivisor (f z j))

namespace Zeros

variable [Fintype J] {f : Ω → J → ℤ} (Z : Zeros B f)

def F := minimum Z.Z

theorem nonnegative : 0 ≤ Z.F := minimum_nonneg Z.effective

def metric : Section Ω := B.canonical Z.nonnegative

def comparison (v : W → Ω) : LocalHeights.Minimum (f ∘ v) where
  metric := Z.metric.frame ∘ v
  divides j := (B.T.below (B.realizes Z.nonnegative) (Z.graph j)
    (B.monotone (minimum_le _ _))).along v

theorem good : B.Good (B.classes Z.F) Z.metric.frame := B.good Z.nonnegative

end Zeros

end BoxMoments.Relative
