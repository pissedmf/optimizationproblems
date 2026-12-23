module

public import BoxMoments.Relative.Minima
public import BoxMoments.LocalHeights.Minimum

/-!
# A quotient of nested ideal metrics

Given two lists of generators on an affine open, one obtained by
adjoining a single function, use the product metric on the first
principalization and divide out the second. The resulting metric is
the canonical metric of the effective residual divisor.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Relative

open Geometry LocalHeights Birational Sections

variable {J Ω W : Type*} {Y : FixedPair} {u : Ω → Y.datum.Point}
    {B : Polarization (Y := Y) u} {f : Ω → J → ℤ} {v : Ω → ℤ}
    {a b : Div B.n}

def nestedSection (ha : 0 ≤ a) (hb : 0 ≤ b) : Section Ω := B.canonical (le_inf ha hb)

def differenceSection (B : Polarization (Y := Y) u) (a b : Div B.n) : Section Ω :=
  B.canonical (residual_pos a b)

theorem product_represents (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.T.represents (B.pull a)
      ((differenceSection B a b).product (nestedSection (B := B) ha hb)).frame := by
  rw [Section.product_frame]
  have he := B.T.tensor (B.realizes (residual_pos a b)) (B.realizes (le_inf ha hb))
  have eq : B.pull (residual a b) + B.pull (a ⊓ b) = B.pull a := by
    rw [← map_add]
    exact congrArg B.pull (sub_add_cancel a (a ⊓ b))
  rw [eq] at he
  exact he

variable [Fintype J]

structure Nested (B : Polarization (Y := Y) u) (a b : Div B.n)
    (f : Ω → J → ℤ) (v : Ω → ℤ) where
  ha : 0 ≤ a
  hb : 0 ≤ b
  first : Generators ((differenceSection B a b).product (nestedSection (B := B) ha hb))
    (fun _ _ => True) f
  second : Generators (nestedSection (B := B) ha hb) (fun _ _ => True)
    (fun z => LocalHeights.extend (f z) (v z))

namespace Nested

variable [Nonempty J] (N : Nested B a b f v) (t : W → Ω)

def transport {s g : ℕ → W → ℝ} (e : s = g) (M : Metrics.Effective g) :
    Metrics.Effective s := e.symm ▸ M

theorem transport_frame {s g : ℕ → W → ℝ} (e : s = g) (M : Metrics.Effective g) (z : W) :
    ofEffective (transport e M) z = ofEffective M z := by
  subst g
  rfl

def quotient : LocalHeights.Quotient (f ∘ t) (v ∘ t) where
  first p := ((differenceSection B a b).product (nestedSection (B := B) N.ha N.hb)).norm p ∘ t
  second p := (nestedSection (B := B) N.ha N.hb).norm p ∘ t
  frames := N.first.frames.along t (fun _ _ _ => trivial)
  added := N.second.frames.along t (fun _ _ _ => trivial)
  effective := by
    let C := differenceSection B a b
    let H := nestedSection (B := B) N.ha N.hb
    change Metrics.Effective (fun p w => (C.product H).norm p (t w) / H.norm p (t w))
    have he : (fun p w => (C.product H).norm p (t w) / H.norm p (t w)) =
        (fun p => C.norm p ∘ t) := funext fun p => funext fun w =>
      congrFun (congrFun (C.quotient H) p) (t w)
    exact transport he (C.effective.along t)

theorem metric (z : W) :
    (N.quotient t).metric z = (differenceSection B a b).frame (t z) := by
  let C := differenceSection B a b
  let H := nestedSection (B := B) N.ha N.hb
  have e : (fun p w => (C.product H).norm p (t w) / H.norm p (t w)) =
      (fun p => C.norm p ∘ t) := funext fun p => funext fun w =>
    congrFun (congrFun (C.quotient H) p) (t w)
  exact transport_frame e (C.effective.along t) z

end Nested

end BoxMoments.Relative
