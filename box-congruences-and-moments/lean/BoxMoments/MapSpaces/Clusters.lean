module

public import BoxMoments.MapSpaces.Witness

/-!
# Constructing the clustered problems on one source

All sites have the same contact divisor and the same allowance.
The bases at a Frobenius power are those of the complete enlarged
pole spaces, with the powers of the starting functions represented
in these bases.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces.Paths

open Poles Curve Dimension Deformations Systems Clustered

variable {Z ι : Type*} [Fintype ι] {r : ℕ} {Λ : Finset (ι → ℕ)}
    {S : Source} {U : Original S Z ι r} {a : Entries Λ → Z}
    (h : Active U a) (D : S.α →₀ ℕ) (K N : ℕ)

def original (j : Fin r) : Site S.k S.F S.α Λ K N where
  curve := U.C
  n := (U.basis j).n
  b := (U.basis j).b
  poles := U.H j
  independent := (U.basis j).independent
  bounded := (U.basis j).bounded
  c := U.z ∘ a
  initial := pack ((U.basis j).vector (U.x j))
  s := D.support.card
  q := marks D
  m i := D (marks D i)
  pos := marked_pos D
  A i := allowance h K (marks D i)
  parameter i := U.T (marks D i)
  allowance i l := (site_le U a _ j l).trans (poles_le h K _)
  regular i l := (neg_le_neg (Int.ofNat_le.mpr
    ((base_le U a _ l).trans (poles_le h K _)))).trans (U.base (a l) _)
  test i _ := by
    have he : value (U.basis j).b (unpack (pack ((U.basis j).vector (U.x j)))) =
        U.x j := funext (U.original j)
    rw [he]
    exact witness h K (marks D i) j

def basis {e : ℕ} (he : 0 < e) (j : Fin r) : PoleBasis (original h D K N j) e where
  n := (U.lifted e j).n
  b := (U.lifted e j).b
  independent := (U.lifted e j).independent
  bounded := (U.lifted e j).bounded
  initial := pack ((U.lifted e j).vector (fun i => U.x j i ^ e))
  section_eq i := (U.powered he j i).trans (congrArg (· ^ e) (U.original j i)).symm

variable [Fintype Z]

def base : ClusterBase Λ K N r where
  S := S
  profile := U.profile
  f := degree D
  site := original h D K N
  common _ := total D

def pulled (n : ℕ) (j : Fin r) :=
  (base h D K N).pulled n j (basis h D K N (Original.positive S n) j)

end BoxMoments.MapSpaces.Paths
