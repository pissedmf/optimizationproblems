module

public import BoxMoments.MapSpaces.Clusters

/-!
# Mapping the constrained family into the clustered loci

The zero divisors dominate the moving common divisor by pullback of
the original ideals. Once the common equations are imposed, all rows
are in the required vanishing subspaces. The residual divisor does
not enter the imposed equations.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces.Paths

open Poles Curve Dimension Deformations Systems Clustered

variable {Z ι : Type*} [Fintype Z] [Fintype ι] {r n : ℕ} {Λ : Finset (ι → ℕ)}
    {S : Source} {U : Original S Z ι r} {a : Entries Λ → Z}
    {D : S.α →₀ ℕ} {P : Selection U (Original.exponent S n)} {M : Universal P}
    (h : Active U a) (K N : ℕ) (B : M.Pull D)

def Divides (a : Entries Λ → Z) : Prop :=
  ∀ y j l p, B.E y p ≤ zeros U.C (Cluster.value (M.z y ∘ a) l (M.x y j)) p

theorem coefficients_eq (y : M.A.Point) (hy : B.cut.Meets y) (j) :
    (pulled h D K N n j).c = M.z y ∘ a := by
  funext l
  exact ((base h D K N).after n (U.z (a l))).trans (B.shared y hy (a l)).symm

theorem image (hd : Divides B a) (y : M.A.Point) (hy : B.cut.Meets y) (j : Fin r) :
    pack ((U.lifted (Original.exponent S n) j).vector (M.x y j)) ∈
      (pulled h D K N n j).locus := by
  intro i l
  let W := U.lifted (Original.exponent S n) j
  change (U.C.place (marks D i)).atLeast (Original.exponent S n * D (marks D i))
    (Cluster.value (pulled h D K N n j).c l (value W.b (W.vector (M.x y j))))
  rw [coefficients_eq h K N B y hy j,B.on_site y hy]
  exact B.vanishes (Original.positive S n) y hy _ (hd y j l) i

def amplified (hd : Divides B a) : (base h D K N).Amplified n where
  chart := B.cut.chart
  tangent := B.tangent
  basis := basis h D K N (Original.positive S n)
  recovery := by
    let W := U.lifted (Original.exponent S n)
    let V := fun j => (pulled h D K N n j).locus
    have hI : (fun j => pack ((W j).vector (B.result.x M.A.origin j))) =
        (fun j => (basis h D K N (Original.positive S n) j).initial) :=
      funext fun j => congrArg (fun x => pack ((W j).vector x)) (Universal.Pull.initial M j)
    exact Eq.mp (congrArg (fun t => Recovery B.cut.chart.family V t) hI)
      (B.result.recovery W V (image h K N B hd))

end BoxMoments.MapSpaces.Paths
