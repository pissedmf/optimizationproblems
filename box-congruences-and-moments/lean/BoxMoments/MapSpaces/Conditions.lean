module

public import BoxMoments.MapSpaces.Universal

/-!
# Consequences of the imposed equations

Their common zero set has fixed shared coordinates, fixed boundary
pullbacks, fixed pole bounds at every site, and fixed pullback of the
common contact divisor. All statements hold on the same set.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces.Universal.Pull

open Poles Curve Deformations

variable {Z ι : Type*} [Fintype Z] {r e : ℕ} {S : Source}
    {U : Original S Z ι r} {P : Selection U e} {M : Universal P}
    {D : S.α →₀ ℕ} (B : M.Pull D)

def cut : Cut M.A U.profile e (e * degree D) where
  base i := (M.baseRead ((Fintype.equivFin Z).symm i)).equations
  boundary i := (M.component i).equations (scaled (U.boundary i) e)
  common := B.common.equations (scaled D e)

def tangent := B.cut.tangent M.theory

variable (y : M.A.Point) (hy : B.cut.Meets y)

include hy in
theorem shared (i : Z) : M.z y i = U.z i ^ e := by
  obtain ⟨a,rfl⟩ := (Fintype.equivFin Z).symm.surjective i
  refine Eq.trans ?_ (M.shared _)
  exact (M.baseRead _).locks (fun z => M.B z _) (fun z => M.pole z _)
    (fun z => M.cost z _) y (hy.1 a)

include hy in
theorem boundary (i : Fin U.u) : M.boundary y i = e • U.boundary i :=
  (M.component i).same (scaled _ _) y (hy.2.1 i)

include hy in
theorem common_eq : B.E y = e • D :=
  B.common.same (scaled _ _) y hy.2.2

include hy in
theorem bounded (j i) : U.C.bounded (e • U.H j i) (M.x y j i) := by
  have h := M.bounded y j i
  rwa [show M.boundary y = fun l => e • U.boundary l from funext (B.boundary y hy),
    combine_scaled] at h

def result : Readout U.T B.cut (fun j i => e • U.H j i) where
  x := M.x
  bounded := B.bounded
  samples := M.samples
  distinguish y w hy hw hx := by
    apply M.generic.determine
    funext a
    rcases a with i|⟨j,i⟩
    · exact (B.shared y hy i).trans (B.shared w hw i).symm
    exact congrFun (congrFun hx j) i

end BoxMoments.MapSpaces.Universal.Pull
