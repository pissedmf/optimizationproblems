module

public import BoxMoments.Relative.Points
public import BoxMoments.Families.Diagonal

/-!
# Affine input to simultaneous resolution

The point on the diagonal need not lie on the graph of the inverse
map. It lies in the smooth fibre with all tests active. Away from the
diagonal a single coordinate separates all copies generically.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Relative

open Geometry Asymptotic Families LocalHeights Support

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L}

structure Prepared (D : Families.Patch V) (r : ℕ) (T : Tests ι κ L) where
  M : Families.Model V D.E.P r κ
  absolute : ∀ (F : Type) [Field F] [Algebra ℚ F],
    ((relations V D.E.P r κ).map (map (algebraMap ℚ F))).IsPrime
  eqn : ∀ j : Fin r, ∀ f : V.equations, M.A.poly (insertAt D.E.P j (D.E.equation f)) = 0
  active : ∀ j : Fin r, M.A.poly (insertAt D.E.P j D.w) ≠ 0
  tests : ∀ j : Fin r, ∀ l : L, M.A.poly (testAt D.E.P T j l) ≠ 0
  separates : ∃ i, Function.Injective (fun j : Fin r => M.A.poly (X (site D.E.P j i)))
  center : ∃ x ∈ zeros V.ideal, ∃ c : κ → S.ground, ∀ j : Fin r,
    let y := tuple D.E.P (fun _ : Fin r => x) c
    eval₂Hom (Int.castRingHom S.ground) y (insertAt D.E.P j D.w) ≠ 0 ∧
    ∀ l, eval₂Hom (Int.castRingHom S.ground) y (testAt D.E.P T j l) ≠ 0

def affine [Finite L] (D : Families.Patch V) (r : ℕ) (T : Tests ι κ L) :
    Prepared D r T where
  M := Families.model V D.E.P r κ
  absolute _ _ _ := Families.integral V D.E.P r κ
  eqn := Families.Model.equations D.E _
  active j := (Families.Model.remains _ _ j).mpr D.active
  tests := Families.Model.test_ne T _
  separates := Families.off_diagonal V D.E.P _
  center := Families.diagonal V D.E.P T r D.active

structure Compactification (P : Prepared D r T) where
  Y : FixedPair
  B : Birational.Chart Y P.M.R

def Compactification.chart {P : Prepared D r T} (C : Compactification P) :
    Relative.Chart D r T := ⟨P.M,C.Y,C.B⟩

end BoxMoments.Relative
