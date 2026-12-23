module

public import BoxMoments.MapSpaces.Leading

/-!
# Mapping the constrained family into all partial-coefficient loci

Pullback of the inclusion of the full evaluation ideals in the
common principal ideal is the only contact input. No partial
coefficient is fixed on the moving family.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces.Leading

open Poles Curve Dimension Deformations

variable {Z ι : Type*} [Fintype Z] [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {r e : ℕ} {S : Source} {U : Original S Z ι r}
    {P : Selection U e} {M : Universal P} {D : S.α →₀ ℕ}
    (a : Grid.rect d → Z) (B : M.Pull D)

def Divides : Prop :=
  ∀ y j p, B.E y p ≤ zeros U.C (Grid.top d (coefficients a (M.z y)) ∅ (M.x y j)) p

theorem image (he : 0 < e) (h : Divides a B) (y : M.A.Point) (hy : B.cut.Meets y)
    (j : Fin r) : (U.lifted e j).vector (M.x y j) ∈ (lifted U a D e j).solutions := by
  intro i
  change Grid.top d (fun t => (coefficients a U.z t)^e) ∅
    (value (U.lifted e j).b ((U.lifted e j).vector (M.x y j))) ∈
      (U.C.place (marks D i)).vanish (e * D (marks D i))
  rw [← coefficients_eq a B he y hy,B.on_site y hy,Place.mem]
  exact Or.inr ((U.C.place _).atLeast_iff.mp (B.vanishes he y hy _ (h y j) i))

def amplified (he : 0 < e) (h : Divides a B) : (base U a D).Amplified e where
  chart := B.cut.chart
  tangent := B.tangent
  site := lifted U a D e
  pull := power U a D he
  recovery := by
    have hI : (fun j => pack ((U.lifted e j).vector (B.result.x M.A.origin j))) =
        (fun j => pack (lifted U a D e j).initial) := by
      funext j
      exact congrArg (fun x => pack ((U.lifted e j).vector x))
        (Universal.Pull.initial M j)
    let V := fun j => pack '' (lifted U a D e j).solutions
    exact Eq.mp (congrArg (fun t => Recovery B.cut.chart.family V t) hI)
      (B.result.recovery (U.lifted e) V (fun y hy j => ⟨_,image a B he h y hy j,rfl⟩))

end BoxMoments.MapSpaces.Leading
