module

public import BoxMoments.Relative.Identity
public import BoxMoments.Relative.Nested

/-!
# Building the partial-coefficient comparison

Principalize the ideal of the full evaluations and each sum obtained
by adding one partial coefficient. The difference of the two divisors
has the chosen quotient metric. It contributes with a negative sign.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Relative.Leading

open Geometry Asymptotic LocalHeights Support Sections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    {G : Relative.Chart D r (partials d)} {pairs : FixedPair → Prop}

def full (z : G.Point) (j : Fin r) := (partials d).eval ∅ (z.x j) z.c

def top (z : G.Point) (j : Blocks ι r) := (partials d).eval j.2.val (z.x j.1) z.c

structure Graphs (R : Resolution pairs G) where
  C : Coordinates R.B
  original : Zeros R.B (full (G := G))
  extra : Zeros R.B (top (G := G))
  generators : ∀ j, Nested R.B original.F (extra.Z j) (full (G := G)) (fun z => top z j)

variable {R : Resolution pairs G} (A : Graphs R)

def E (j : Blocks ι r) := residual A.original.F (A.extra.Z j)

def frame (j : Blocks ι r) :=
  (differenceSection R.B A.original.F (A.extra.Z j)).frame

theorem good (j : Blocks ι r) : R.B.Good (R.B.classes (E A j)) (frame A j) :=
  R.B.good (residual_pos _ _)

def list : System R.B (Option (Blocks ι r)) where
  cls
    | none => A.C.initial R.F + (1:ℝ) • R.B.classes A.original.F
    | some j => (∑ i ∈ j.2.val, (d i:ℝ) • R.B.classes (A.C.H j.1 i)) -
        (1:ℝ) • R.B.classes (E A j)
  metric
    | none => fun z => R.F.before z + (2:ℝ) • poles (base z) + (1:ℝ) • A.original.metric.frame z
    | some j => fun z => (∑ i ∈ j.2.val, (d i:ℝ) • pole (z.x j.1 i)) -
        (1:ℝ) • frame A j z
  good
    | none => (A.C.initial_good R.F).add (A.original.good.scale 1 ⟨1,by simp⟩)
    | some j => (A.C.weighted j.1 j.2.val d).sub ((good A j).scale 1 ⟨1,by simp⟩)

theorem charts (hr : 3 ≤ r) {O : G.Y.datum.Point → Prop} (hO : ∀ᶠ y in G.Y.datum.generic, O y) :
    Nonempty (LocalHeights.Leading V d R.inverse ((list A).model R.allowed) O) := by
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨Q⟩ := G.lifts hO
  let u := G.specialize Q
  refine ⟨R.lift (list A) Q hr,A.original.comparison u,
    (fun j => (A.generators j).quotient u),?_,fun j => ?_⟩
  · exact same (fun z => (list A).agrees none (u z))
  apply same
  intro z
  change Site Q.Q at z
  change (list A).global (some j) (G.point (u z)) =
    (∑ i ∈ j.2.val, (d i:ℝ) • pole ((u z).x j.1 i)) -
      (1:ℝ) • ((A.generators j).quotient u).metric z
  rw [(list A).agrees,(A.generators j).metric u z]
  rfl

def model (hr : 3 ≤ r) (h : Deformations.Reductions d r (list A).classes) :
    LocalHeights.LeadingModel (FixedPair.dataOf pairs) V D.E.P d r where
  H := (list A).model R.allowed
  R := R.inverse
  reductions := h
  charts _ := charts A hr

end BoxMoments.Relative.Leading
