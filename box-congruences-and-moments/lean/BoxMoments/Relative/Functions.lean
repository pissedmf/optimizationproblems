module

public import BoxMoments.Relative.Coordinates
public import BoxMoments.Relative.Witness
public import BoxMoments.Relative.Cost

/-!
# The actual rational functions at the generic point

Evaluate in the fraction field of the affine coordinate ring. No
nonvanishing condition on the witnesses needs to be added to the
ambient family. It follows from the freely varying coefficient grid.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Relative.Chart

open Families Asymptotic Geometry Support Systems

variable {ι κ L : Type*} {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L}

abbrev FieldOf (G : Relative.Chart D r T) := FractionRing G.M.R

def read (G : Relative.Chart D r T) (i : D.E.P.Variables r ι κ) :=
  algebraMap G.M.R G.FieldOf (G.M.A.q (X i))

variable [Fintype κ] (G : Relative.Chart D r T)

omit [Fintype κ] in
theorem value (p : MvPolynomial (D.E.P.Variables r ι κ) ℤ) :
    eval₂Hom (Int.castRingHom G.FieldOf) G.read p =
      algebraMap G.M.R G.FieldOf (G.M.A.poly p) := by
  suffices h : eval₂Hom (Int.castRingHom G.FieldOf) G.read =
      (algebraMap G.M.R G.FieldOf).comp G.M.A.poly from DFunLike.congr_fun h p
  apply ringHom_ext
  · intro n
    simp [Birational.Presentation.poly]
  intro j
  simp [read,Birational.Presentation.poly]

def x (j : Fin r) (i : ι) := G.read (.inr (j,i))

def c (a : κ) := G.read (.inl (.inr a))

def b (i : Fin D.E.P.k) := G.read (.inl (.inl i))

omit [Fintype κ] in
theorem generic : G.read = put D.E.P G.b G.x G.c := by
  funext i
  rcases i with (j|j)|j <;> rfl

theorem active (j : Fin r) (l : L) :
    ∑ k, eval₂Hom (Int.castRingHom G.FieldOf) (G.x j) (T.b l k) * G.c k ≠ 0 := by
  rw [← read_test D.E.P T G.b,← G.generic,G.value]
  exact (map_ne_zero_iff _ (IsFractionRing.injective G.M.R G.FieldOf)).mpr (G.M.test_ne T j l)

end BoxMoments.Relative.Chart

namespace BoxMoments.Relative.Paths

open Families Asymptotic Geometry Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {r : ℕ}
    (G : Relative.Chart D r (Systems.tests Λ hz))

def inputs (j : Fin r) : Witness.Vars Λ → G.FieldOf := Sum.elim G.c (G.x j)

def form (j : Fin r) := eval₂Hom (Int.castRingHom G.FieldOf) (inputs G j)

theorem detected (j : Fin r) (K : ℕ) : ∃ b ∈ Witness.tests Λ K, form G j b ≠ 0 :=
  Relative.active hz G.c (G.x j) K ⟨0,hz⟩ (G.active j _)

end BoxMoments.Relative.Paths
