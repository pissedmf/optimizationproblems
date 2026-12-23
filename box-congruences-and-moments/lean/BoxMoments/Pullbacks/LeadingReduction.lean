module

public import BoxMoments.Pullbacks.Leading

/-!
# Partial-coefficient reductions from pullbacks

The degree identity is proved for the whole list. On the universal
family, domination by each full zero divisor follows from monotonicity.
These two facts supply the numerical reduction and the amplified
comparison at every power.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pullbacks.Leading

open Geometry Asymptotic Support Relative Poles Sections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r : ℕ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (partials d)} {pairs : FixedPair → Prop}
    {R : Resolution pairs G} {A : Relative.Leading.Graphs R} {c : Dual R.B.dim}

namespace Curve

variable (Y : Curve A c)

theorem degrees : (Relative.Leading.list A).classes.degrees c = Y.base.classes := by
  funext i
  cases i with
  | none =>
    change c (A.C.initial R.F + (1:ℝ) • R.B.classes A.original.F) =
      Y.W.U.profile.degree + Poles.Curve.degree Y.contacts
    rw [one_smul,map_add,Y.W.initial,Y.W.degree _ A.original.nonnegative]
  | some j =>
    change c ((∑ i ∈ j.2.val, (d i:ℝ) • R.B.classes (A.C.H j.1 i)) -
        (1:ℝ) • R.B.classes (Relative.Leading.E A j)) =
      ((Y.base.site j.1).data.cost d j.2.val:ℝ) - (Y.base.site j.1).data.degree j.2.val
    rw [one_smul,map_sub,Y.weighted,Y.degree]

theorem lifted (n : ℕ) :
    Nonempty (Y.base.Amplified (Y.base.S.p^(Y.base.S.b*n))) := by
  refine ⟨MapSpaces.Leading.amplified Sum.inr (Y.maps n).common
    (MapSpaces.Original.positive Y.W.field n) ?_⟩
  intro y j p
  exact (Y.maps n).below (minimum_le A.original.Z j) (Y.original n j) y p

end Curve

def Curves (A : Relative.Leading.Graphs R) := ∀ c ∈ R.B.covering, Nonempty (Curve A c)

theorem reductions (h : Curves A) :
    Deformations.Reductions d r (Relative.Leading.list A).classes := by
  intro c hc
  obtain ⟨Y⟩ := h c hc
  exact ⟨Y.base,Y.degrees,Y.lifted⟩

end BoxMoments.Pullbacks.Leading
