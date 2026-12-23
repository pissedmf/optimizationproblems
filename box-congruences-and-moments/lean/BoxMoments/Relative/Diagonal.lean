module

public import BoxMoments.Relative.Points
public import BoxMoments.Relative.Lists
public import BoxMoments.Discrepancy.Chart

/-!
# The logarithmic discrepancy of the small diagonal

The ordinary chart has one normal coordinate for each dimension of
the quotient tangent space. The other charts contribute only regular
logarithmic volume ratios. Apply the divisor rules to the resulting
effective difference.
-/

@[expose] public section

noncomputable section

open Module

namespace BoxMoments.Relative

open Geometry Asymptotic LocalHeights Support Sections

structure Directions (d : ℕ) where
  k : Type
  W : Type
  [field : Field k]
  [add : AddCommGroup W]
  [module : Module k W]
  [finite : FiniteDimensional k W]
  dimension : finrank k W = d

attribute [instance] Directions.field Directions.add Directions.module Directions.finite

namespace Directions

variable {d : ℕ} (A : Directions d)

def order (r : ℕ) := finrank A.k (Families.Normal A.k A.W r) - 1

theorem order_eq {r : ℕ} (hr : 1 ≤ r) : A.order r = d * (r-1) - 1 := by
  rw [order,Families.codimension _ _ _ hr,A.dimension]

end Directions

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L} {G : Chart D r T}

abbrev Polarized (G : Chart D r T) := Polarization (Y := G.Y) G.point

structure Blowup (B : Polarized G) where
  tangent : Directions D.d
  prime : Fin B.m → Discrepancy.Prime
  exceptional : Fin B.m → Bool
  J : ∀ i, (prime i).K
  chart : ∀ i, Discrepancy.Chart (prime i) (tangent.order r) (exceptional i) (J i)
  kd : Div B.n
  upstairs : Div B.m
  volume : ∀ i, (prime i).v (J i) = ↑(upstairs i - B.pull kd i)
  before : G.Point → Frame
  after : G.Point → Frame
  first : B.T.represents (B.pull kd) before
  second : B.T.represents upstairs after
  reads : ∀ z, Sections.total (after z) = G.Y.hKD (G.point z)
  E : Birational.Section G.Point
  centre : B.T.represents (Discrepancy.multiplicity ∘ exceptional) E.frame
  ideal : Birational.Generators E G.good G.differences

namespace Blowup

variable {B : Polarized G} (F : Blowup B)

theorem effective (hr : 1 ≤ r) :
    B.pull F.kd + (D.d * (r-1) - 1) • (Discrepancy.multiplicity ∘ F.exceptional) ≤ F.upstairs := by
  intro i
  rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,Function.comp_apply]
  have h := (F.chart i).coefficient _ (F.volume i)
  rw [F.tangent.order_eq hr] at h
  exact add_le_of_le_sub_left h

def discrepancy (hr : 1 ≤ r) :
    Below (fun z => F.before z + coefficient D.d r • F.E.frame z) F.after :=
  B.T.below (B.T.tensor F.first (B.T.power F.centre _)) F.second (F.effective hr)

theorem main : B.Good (B.classes F.kd) F.before := B.extend F.kd F.before F.first

end Blowup

end BoxMoments.Relative
