module

public import BoxMoments.MapSpaces.ExactSite
public import BoxMoments.Deformations.Identity

/-!
# From equations on the recovery chart to the exact comparison

Restrict every defining equation along the universal map. Once the
parameter morphisms are fixed they give equations over the common
ring at the selected marks. No extra contact equations are needed.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.MapSpaces.Exact

open Dimension Deformations Families

variable {Z ι J : Type*} [Fintype Z] [Fintype ι] [Fintype J] {b r K n : ℕ}
    {S : Source} {U : Original S Z ι r} {a : Fin b → Z}
    {w : Expression b ι} {Q : J → Expression b ι}
    {P : Selection U (Original.exponent S n)} (M : Universal P)

def base (U : Original S Z ι r) : IdentityBase ι r where
  S := S
  profile := U.profile
  poles := U.H

def Equations (a : Fin b → Z) (Q : J → Expression b ι) : Prop :=
  ∀ y j l, test (M.z y ∘ a) (M.x y j) (Q l) = 0

structure Open (U : Original S Z ι r) (a : Fin b → Z) (Q : J → Expression b ι)
    (w : Expression b ι) (K : ℕ) : Prop where
  active : ∀ j, test (U.z ∘ a) (U.x j) w ≠ 0
  rigid : ∀ (b' : MvPolynomial (Fin b) ℤ →+* S.k) (y : ι → S.k),
      eval₂Hom b' y w ≠ 0 → Rigid Q K b' y

variable (L : ∀ j, Marks U a w K n j)

theorem motion_image (h : Equations M a Q) (y : M.A.Point) (hy : M.empty.cut.Meets y) (j) :
    pack ((U.lifted (Original.exponent S n) j).vector (M.x y j)) ∈ ((L j).system Q).locus := by
  apply (L j).solution Q _ (M.empty.bounded y hy j)
  rw [show c U a n = M.z y ∘ a from funext fun l => (M.empty.shared y hy (a l)).symm]
  exact h y j

def amplified (ho : Open U a Q w K) (h : Equations M a Q) :
    (base U).Amplified K (Original.exponent S n) where
  chart := M.empty.cut.chart
  tangent := M.empty.tangent
  site j := (L j).system Q
  poles _ _ := rfl
  marked _ := rfl
  free j := (L j).free Q (ho.active j) ho.rigid
  recovery := by
    let W := U.lifted (Original.exponent S n)
    let V := fun j => ((L j).system Q).locus
    have hI : (fun j => pack ((W j).vector (M.empty.result.x M.A.origin j))) =
        (fun j => ((L j).system Q).a) :=
      funext fun j => congrArg (fun y => pack ((W j).vector y)) (Universal.Pull.initial M j)
    exact Eq.mp (congrArg (fun t => Recovery M.empty.cut.chart.family V t) hI)
      (M.empty.result.recovery W V (motion_image M L h))

theorem realize (ho : Open U a Q w K) (h : Equations M a Q) :
    Nonempty ((base U).Amplified K (Original.exponent S n)) := by
  let L := fun j => Classical.choice (pick U a w n j K (ho.active j))
  exact ⟨amplified M L ho h⟩

end BoxMoments.MapSpaces.Exact
