module

public import BoxMoments.Pullbacks.Residual
public import BoxMoments.Relative.Coordinates
public import BoxMoments.MapSpaces.Shared

/-!
# Reading the numerical class of a covering curve after reduction

The background specialization inputs concern individual Cartier
divisors, the canonical class, and the components of the reduced
boundary. The class of a comparison list and its degree are computed
from these data.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks

open Geometry Asymptotic Support Relative MapSpaces Poles Sections Deformations

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L} {G : Relative.Chart D r T}
    {pairs : FixedPair → Prop} {R : Resolution pairs G}
    {C : Coordinates R.B} {c : Dual R.B.dim}

structure Spread (R : Resolution pairs G) (C : Coordinates R.B) (c : Dual R.B.dim) where
  field : Source
  U : Original field (Relative.Base D κ) ι r
  pull : Pull R.B.n field.α
  degree : ∀ a, 0 ≤ a → c (R.B.classes a) = Curve.degree (pull.eff a)
  K : Relative.Div R.B.n
  canonical : c (R.B.classes K) = U.canonical
  boundary : Fin U.u → Relative.Div R.B.n
  effective : ∀ i, 0 ≤ boundary i
  logClass : R.F.kd = K + ∑ i, boundary i
  reduced : ∀ i, pull.eff (boundary i) = U.boundary i
  shared : ∀ i, pull.eff (C.Z i) = U.B i
  site : ∀ j i, pull.eff (C.H j i) = U.H j i

namespace Spread

variable (W : Spread R C c)

theorem component (i) : c (R.B.classes (W.boundary i)) = Curve.degree (W.U.boundary i) := by
  rw [W.degree _ (W.effective i),W.reduced]

theorem log :
    c (R.B.classes R.F.kd) = W.U.canonical + ∑ i, (Curve.degree (W.U.boundary i):ℝ) := by
  rw [W.logClass,map_add,map_add,W.canonical,map_sum,map_sum]
  exact congrArg _ (sum_congr rfl (fun i _ => W.component i))

theorem parameter (i) :
    c (R.B.classes (C.Z i)) = Curve.degree (W.U.B i) := by
  rw [W.degree (C.Z i) (C.nonnegative _),W.shared]

theorem coordinate (j i) :
    c (R.B.classes (C.H j i)) = Curve.degree (W.U.H j i) := by
  rw [W.degree (C.H j i) (C.nonnegative _),W.site]

theorem initial : c (C.initial R.F) = W.U.profile.degree := by
  rw [Coordinates.initial,map_add,W.log,map_smul,map_sum,smul_eq_mul,W.U.profile_degree]
  exact congrArg (_ + 2 * ·) (sum_congr rfl (fun i _ => W.parameter i))

end Spread

end BoxMoments.Pullbacks
