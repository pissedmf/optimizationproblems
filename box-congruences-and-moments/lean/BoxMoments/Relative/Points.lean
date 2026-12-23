module

public import BoxMoments.Families.Smooth
public import BoxMoments.LocalHeights.Lift

/-!
# Integral points on the common affine chart

Here the parameter is any integral tuple, not necessarily a specialization
of our sequence. The metric data and divisor classes can therefore be
fixed before any index, exceptional set or auxiliary prime is selected.
-/

@[expose] public section

noncomputable section

open MvPolynomial Filter

namespace BoxMoments.Relative

open Families Geometry Asymptotic LocalHeights Support

variable {ι κ L : Type*} [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L}

structure Chart (D : Families.Patch V) (r : ℕ) (T : Tests ι κ L) where
  M : Families.Model V D.E.P r κ
  Y : FixedPair
  B : Birational.Chart Y M.R

namespace Chart

variable (G : Chart D r T)

structure Point (G : Chart D r T) where
  b : Fin D.E.P.k → ℤ
  c : κ → ℤ
  x : Fin r → ι → ℤ
  f : G.B.Point
  reads : G.M.A.Represents f.val (put D.E.P b x c)
  active : ∀ j l, T.eval l (x j) c ≠ 0

def point (z : G.Point) := G.B.point z.f

def coord (a : Fin r × ι) := G.M.A.q (X (Families.site D.E.P a.1 a.2))

theorem reads (z : G.Point) (a : Fin r × ι) :
    z.f.val (G.coord a) = (z.x a.1 a.2:ℚ) := z.reads _

def good (p : ℕ) (z : G.Point) :=
  (∀ j, ¬p ∣ (eval (z.x j) (MvPolynomial.map (eval z.b) D.w)).natAbs) ∧
  (∀ j l, ¬p ∣ (T.eval l (z.x j) z.c).natAbs)

def differences (z : G.Point) (a : Differences r ι) := z.x a.1 a.2.2 - z.x a.2.1 a.2.2

abbrev Lifts (O : G.Y.datum.Point → Prop) :=
  Families.Model.Lifts G.M G.B T (specializeBase D.E.P D.w) O

variable [Finite ι]

theorem lifts {O : G.Y.datum.Point → Prop} (ho : ∀ᶠ y in G.Y.datum.generic, O y) :
    Nonempty (G.Lifts O) := G.M.lift G.B T D.active ho

omit [Finite ι] in
def specialize {O : G.Y.datum.Point → Prop} (A : G.Lifts O) (z : Site A.Q) : G.Point :=
  ⟨D.E.P.values z.i,z.c,z.x,A.u z,A.coordinates z,z.nonzero⟩

omit [Finite ι] in
theorem good_at {O : G.Y.datum.Point → Prop} (A : G.Lifts O)
    (p : ℕ) (z : Site A.Q) (h : LocalHeights.allowed A.Q p z) : G.good p (G.specialize A z) := by
  rw [LocalHeights.allowed,A.fixed,specialize_base] at h
  exact h

end Chart

end BoxMoments.Relative
