module

public import BoxMoments.Pullbacks.Family
public import BoxMoments.MapSpaces.LeadingMaps
public import BoxMoments.Relative.Leading

/-!
# Degrees of the partial-coefficient list on a covering curve

The original graph gives the order of its zero divisor on the curve.
Principalization of the enlarged ideal identifies the residual degree
with the sum of the uncancelled contacts, truncated at each mark.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks.Leading

open Geometry Asymptotic Support Relative Poles Sections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r : ℕ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V}
    {G : Relative.Chart D r (partials d)} {pairs : FixedPair → Prop}
    {R : Resolution pairs G} {A : Relative.Leading.Graphs R} {c : Dual R.B.dim}

def coeffs {F : Type*} [Zero F] (z : Relative.Base D (Grid.rect d) → F) :=
  MapSpaces.Leading.coefficients Sum.inr z

def top (W : Spread R A.C c) (j : Blocks ι r) :=
  Grid.top d (coeffs W.U.z) j.2.val (W.U.x j.1)

structure Curve (A : Relative.Leading.Graphs R) (c : Dual R.B.dim) where
  W : Spread R A.C c
  active : ∀ j, top W j ≠ 0
  graph : ∀ j p, W.pull.eff (A.extra.Z j) p = MapSpaces.zeros W.U.C (top W j) p
  resolved : ∀ j, Resolved W.U.C W.pull A.original.F (A.extra.Z j)
  maps : ∀ n, Family W A.original.F n
  original : ∀ n j, (maps n).Graph (A.original.Z j)
    (fun y => Grid.top d (coeffs ((maps n).M.z y)) ∅ ((maps n).M.x y j))

namespace Curve

variable (Y : Curve A c)

abbrev contacts := Y.W.pull.eff A.original.F

abbrev base := MapSpaces.Leading.base Y.W.U Sum.inr Y.contacts (d := d)

theorem evaluate (j : Blocks ι r) :
    (Y.base.site j.1).eval j.2.val (Y.base.site j.1).initial = top Y.W j := by
  change Grid.top d (coeffs Y.W.U.z) j.2.val
    (value (Y.W.U.basis j.1).b ((Y.W.U.basis j.1).vector (Y.W.U.x j.1))) = _
  rw [funext (Y.W.U.original j.1)]
  rfl

theorem degree (j : Blocks ι r) :
    c (R.B.classes (Relative.Leading.E A j)) = (Y.base.site j.1).data.degree j.2.val := by
  rw [Relative.Leading.E,Y.W.degree _ (residual_pos _ _),
    (Y.resolved j).degree Y.W.U.T A.original.nonnegative (A.extra.effective j)]
  apply congrArg Nat.cast
  apply sum_congr rfl
  intro i _
  let p := MapSpaces.marks Y.contacts i
  change Y.contacts p - Y.W.pull.eff (A.extra.Z j) p =
    Y.contacts p - (Y.W.U.C.place p).cap (Y.contacts p)
      ((Y.base.site j.1).eval j.2.val (Y.base.site j.1).initial)
  rw [Y.evaluate,Y.graph,MapSpaces.zeros,Place.cap,ite_eq_right (Y.active j)]
  omega

theorem weighted (j : Blocks ι r) :
    c (∑ i ∈ j.2.val, (d i:ℝ) • R.B.classes (A.C.H j.1 i)) =
      (Y.base.site j.1).data.cost d j.2.val := by
  rw [map_sum,Contacts.cost,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Nat.cast_mul,Y.W.coordinate]
  rfl

end Curve

end BoxMoments.Pullbacks.Leading
