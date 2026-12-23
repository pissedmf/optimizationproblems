module

public import BoxMoments.Relative.Centres

/-!
# Specializing the graph and its ideals

At an integral point, the functions used for the affine graph and
the generators of the ideals give the actual lists used in the
height comparisons, including the exceptional diagonal.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Relative.Prepared

open Asymptotic Geometry Families LocalHeights Support Systems

variable {ι κ L : Type*} [Fintype κ] {S : Scale} {V : Fibre S ι}
    {D : Families.Patch V} {r : ℕ} {T : Tests ι κ L}
    {P : Prepared D r T} {C : Compactification P} (z : C.chart.Point)

def readPoint : P.M.R →+* ℚ := z.f.val

theorem difference_value (a : Differences r ι) :
    readPoint z (P.M.difference a) = (C.chart.differences z a : ℚ) := by
  rw [Families.Model.difference,_root_.map_sub,Chart.differences,Int.cast_sub]
  exact congrArg₂ (fun x y : ℚ => x - y) (z.reads (.inr (a.1,a.2.2)))
    (z.reads (.inr (a.2.1,a.2.2)))

theorem equation_value (j : Fin r) (l : L) :
    readPoint z (P.equation (j,l)) = (T.eval l (z.x j) z.c : ℚ) := by
  have he := P.M.A.evaluates z.reads (testAt D.E.P T j l)
  have hi := read_test D.E.P T z.b z.x z.c j l
  rw [show Int.castRingHom ℤ = RingHom.id ℤ by exact Subsingleton.elim _ _] at hi
  exact he.trans (congrArg (Int.cast : ℤ → ℚ) hi)

section Partial

variable [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {A : Prepared D r (partials d)}
    {B : Compactification A} (x : B.chart.Point)

theorem full_value (j : Fin r) :
    readPoint x (A.equation (j,∅)) = (Leading.full x j : ℚ) :=
  equation_value x j ∅

theorem partial_value (a : Blocks ι r) :
    readPoint x (A.equation (a.1,a.2.val)) = (Leading.top x a : ℚ) :=
  equation_value x _ _

end Partial

section Clustered

variable [Fintype ι] {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {Q : Prepared D r (Systems.tests Λ hz)} {B : Compactification Q}
    (y : B.chart.Point)

theorem row_value (a : Fin r × Λ) : readPoint y (Q.equation a) = (Paths.rows y a : ℚ) := by
  rcases a with ⟨i,l⟩
  rw [equation_value,Systems.evaluates]
  rfl

theorem test_value (j : Fin r) (b : Witness.Base Λ) :
    readPoint y (Q.substitute j b) = (Witness.specialize y.c (y.x j) b : ℚ) := by
  suffices h : (readPoint y).comp (Q.substitute j) =
      (Int.castRingHom ℚ).comp (Witness.specialize y.c (y.x j)) from DFunLike.congr_fun h b
  apply ringHom_ext
  · intro a
    simp [substitute,Witness.specialize]
  rintro (a|a)
  · simp only [RingHom.comp_apply,substitute,Witness.specialize,eval₂Hom_X',eval_X]
    exact y.reads (.inl (.inr a))
  simp only [RingHom.comp_apply,substitute,Witness.specialize,eval₂Hom_X',eval_X]
  exact y.reads (.inr (j,a))

theorem word_value {K N} (w : Paths.Word Λ K r N) :
    readPoint y (Q.word K N w) = (Paths.product y w : ℚ) := by
  simp only [word,Paths.product,map_prod,test_value,Int.cast_prod]

end Clustered

end BoxMoments.Relative.Prepared
