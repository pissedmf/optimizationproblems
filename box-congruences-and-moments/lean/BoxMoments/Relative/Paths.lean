module

public import BoxMoments.Relative.Products
public import BoxMoments.Relative.Identity

/-!
# The comparison list for clustered paths

The first class uses the common evaluation divisor. Every other
class subtracts the positive part left by the powered witness ideal.
The allowance and all coefficients are constructed before passing to
a height metric or choosing the exceptional closed set.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Relative.Paths

open Geometry Asymptotic LocalHeights Sections Systems PathGeometry

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r K N : ℕ}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {pairs : FixedPair → Prop}

structure Graphs (R : Resolution pairs G) (K N : ℕ) where
  C : Coordinates R.B
  J : Orders C
  Z : Zeros R.B (rows (G := G))
  generators : Ideals J Z K N

variable {R : Resolution pairs G} (A : Graphs R K N)

def E := residual A.Z.F (allowance A.J K N)

def sectionE := differenceSection R.B A.Z.F (allowance A.J K N)

theorem good : R.B.Good (R.B.classes (E A)) (sectionE A).frame :=
  R.B.good (residual_pos _ _)

variable (ρ : ℚ)

def list : System R.B (Option (Labels Λ r)) where
  cls
    | none => A.C.initial R.F + correction ι K r • R.B.classes A.Z.F
    | some j => (∑ i, (j.2.val i:ℝ) • R.B.classes (A.C.H j.1 i)) -
        (1-(ρ:ℝ)) • R.B.classes (E A)
  metric
    | none => fun z => R.F.before z + (2:ℝ) • poles (base z) +
        correction ι K r • A.Z.metric.frame z
    | some j => fun z => weighted j.2.val (z.x j.1) - (1-(ρ:ℝ)) • (sectionE A).frame z
  good
    | none => (A.C.initial_good R.F).add (A.Z.good.scale _
        ⟨1+(r:ℚ)*(Fintype.card ι:ℚ)*(3/K),by simp [correction,Cluster.rate]⟩)
    | some j => (A.C.weighted j.1 univ j.2.val).sub
        ((good A).scale _ ⟨1-ρ,by simp⟩)

def localClean (hr : 3 ≤ r) {O : G.Y.datum.Point → Prop} (Q : G.Lifts O) :
    LocalHeights.Clean K (Site.x (Q := Q.Q)) Site.c where
  norm p := (sectionE A).norm p ∘ G.specialize Q
  frames := (A.generators.frames hr).along (G.specialize Q) (fun _ _ h => h)
  effective := (sectionE A).effective.along (G.specialize Q)

theorem charts (hr : 3 ≤ r) {O : G.Y.datum.Point → Prop} (hO : ∀ᶠ y in G.Y.datum.generic, O y) :
    Nonempty (LocalHeights.Paths V hz K ρ R.inverse ((list A ρ).model R.allowed) O) := by
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  have : Nonempty Λ := ⟨⟨0,hz⟩⟩
  obtain ⟨Q⟩ := G.lifts hO
  let u := G.specialize Q
  refine ⟨R.lift (list A ρ) Q hr,A.Z.comparison u,localClean A hr Q,?_,fun j => ?_⟩
  · exact same (fun z => (list A ρ).agrees none (u z))
  exact same (fun z => (list A ρ).agrees (some j) (u z))

def model (hr : 3 ≤ r)
    (h : Deformations.ClusterReductions Λ K N (ρ:ℝ) r (list A ρ).classes.numerical) :
    LocalHeights.PathModel (FixedPair.dataOf pairs) V D.E.P hz K N ρ r where
  H := (list A ρ).model R.allowed
  R := R.inverse
  reductions := h
  charts _ := charts A ρ hr

end BoxMoments.Relative.Paths
