module

public import BoxMoments.Pullbacks.Spread

/-!
# Restricting a shared ideal along the universal map

Work on the affine neighborhood where every generically nonzero
evaluation stays nonzero in the function field. Inclusion of the
ideals gives the required bound on zeros by monotonicity of the
pullback for each moving map, before imposing any conditions.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pullbacks

open Geometry Asymptotic Support Relative MapSpaces Poles Sections Deformations

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r n : ℕ} {T : Tests ι κ L} {G : Relative.Chart D r T}
    {pairs : FixedPair → Prop} {R : Resolution pairs G}
    {C : Coordinates R.B} {c : Dual R.B.dim} {W : Spread R C c}

abbrev Spread.selection (W : Spread R C c) (n : ℕ) :=
  MapSpaces.select W.U (Original.exponent W.field n)

structure Family (W : Spread R C c) (a : Relative.Div R.B.n) (n : ℕ) where
  M : Universal (W.selection n)
  pull : M.A.Point → Pull R.B.n W.field.α
  contact : Cartier W.U.T (Original.exponent W.field n • W.pull.eff a)
    (fun y => (pull y).eff a)

namespace Family

variable {a : Relative.Div R.B.n} (B : Family W a n)

def common : B.M.Pull (W.pull.eff a) :=
  ⟨fun y => (B.pull y).eff a,B.contact⟩

def Graph (b : Relative.Div R.B.n) (f : B.M.A.Point → W.field.F) :=
  ∀ y p, (B.pull y).eff b p = MapSpaces.zeros W.U.C (f y) p

theorem below {b : Relative.Div R.B.n} {f : B.M.A.Point → W.field.F} (h : a ≤ b)
    (g : B.Graph b f) (y : B.M.A.Point) (p : W.field.α) :
    B.common.E y p ≤ MapSpaces.zeros W.U.C (f y) p :=
  ((B.pull y).le h p).trans_eq (g y p)

end Family

end BoxMoments.Pullbacks
