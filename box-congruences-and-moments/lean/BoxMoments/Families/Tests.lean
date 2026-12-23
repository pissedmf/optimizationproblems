module

public import BoxMoments.Families.Equations

/-!
# The open of active evaluations

Every evaluation has a free coefficient with coefficient polynomial one.
In particular each is nonzero even upon restriction to the small diagonal.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights Support

variable {ι κ L A : Type*} {S : Scale} {r : ℕ} {V : Fibre S ι} (P : Parameters S)
  [Fintype κ] [CommRing A] (T : Tests ι κ L)

def testAt (j : Fin r) (l : L) : MvPolynomial (P.Variables r ι κ) ℤ :=
  ∑ k, rename (site P j) (T.b l k) * X (.inl (.inr k))

theorem read_test (b : Fin P.k → A) (x : Fin r → ι → A) (c : κ → A) (j : Fin r) (l : L) :
    eval₂Hom (Int.castRingHom A) (put P b x c) (testAt P T j l) =
      ∑ k, eval₂Hom (Int.castRingHom A) (x j) (T.b l k) * c k := by
  rw [testAt,map_sum]
  apply sum_congr rfl
  intro k _
  rw [_root_.map_mul,eval₂Hom_X']
  congr 1
  rw [eval₂Hom_rename]
  rfl

theorem read_test_int (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) (j : Fin r) (l : L) :
    eval (P.coordinates i x c) (testAt P T j l) = T.eval l (x j) c := by
  have h := read_test P T (P.values i) x c j l
  rw [show Int.castRingHom ℤ = RingHom.id ℤ by exact Subsingleton.elim _ _] at h
  exact h

theorem unit_test (x : Fin r → ι → S.ground) (j : Fin r) (l : L) :
    ∃ c : κ → S.ground, eval₂Hom (Int.castRingHom S.ground) (tuple P x c) (testAt P T j l) = 1 := by
  classical
  obtain ⟨k,hk⟩ := T.unit l
  refine ⟨fun i => if i = k then 1 else 0,?_⟩
  rw [tuple,read_test,sum_eq_single k]
  · rw [ite_eq_left rfl,hk,map_one,one_mul]
  · intro i _ h
    rw [ite_eq_right h,mul_zero]
  exact fun h => (h (mem_univ _)).elim

namespace Model

variable {P} (M : Model V P r κ)

theorem test_ne (j : Fin r) (l : L) : M.A.poly (testAt P T j l) ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_site V
  obtain ⟨c,hc⟩ := unit_test P T (fun _ => x) j l
  apply (M.lives _).mpr
  refine ⟨fun _ => x,c,fun _ => hx,?_⟩
  rw [read_integral]
  exact hc.trans_ne one_ne_zero

end Model

end BoxMoments.Families
