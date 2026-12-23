module

public import BoxMoments.Families.Tests

/-!
# A nonempty smooth open on the small diagonal

The site conditions and all the linear tests in the shared coefficients
hold simultaneously somewhere on the diagonal. Variation also gives a
single coordinate separating any prescribed pair of independent copies.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic LocalHeights Support

variable {ι κ L : Type*} {r : ℕ} {S : Scale} (V : Fibre S ι) (P : Parameters S)

theorem simultaneously [Fintype κ] [Finite L] (T : Tests ι κ L) (x : Fin r → ι → S.ground) :
    ∃ c : κ → S.ground, ∀ j l,
      eval₂Hom (Int.castRingHom S.ground) (tuple P x c) (testAt P T j l) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite L
  let f (a : Fin r × L) := MvPolynomial.map S.reduce (integralize P (testAt P T a.1 a.2))
  choose g hg using fun a => section_affine (f a) x
  have eq (a : Fin r × L) (c) : eval c (g a) =
      eval₂Hom (Int.castRingHom S.ground) (tuple P x c) (testAt P T a.1 a.2) := by
    rw [hg]
    exact read_integral P S.reduce _ _ _
  have hn (a) : g a ≠ 0 := by
    obtain ⟨c,hc⟩ := unit_test P T x a.1 a.2
    rw [← eq a] at hc
    intro he
    rw [he,map_zero] at hc
    exact zero_ne_one hc
  have hp : ∏ a, g a ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => hn a)
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro c
  obtain ⟨j,l,he⟩ := h c
  rw [map_prod,map_zero]
  exact prod_eq_zero (mem_univ (j,l)) ((eq _ _).trans he)

theorem diagonal [Fintype κ] [Finite L] (T : Tests ι κ L) (r : ℕ)
    {w : Expression P.k ι} (hw : map S.reduce (specializeBase P w) ∉ V.ideal) :
    ∃ x ∈ zeros V.ideal, ∃ c : κ → S.ground, ∀ j : Fin r,
      let y := tuple P (fun _ : Fin r => x) c
      eval₂Hom (Int.castRingHom S.ground) y (insertAt P j w) ≠ 0 ∧
      ∀ l, eval₂Hom (Int.castRingHom S.ground) y (testAt P T j l) ≠ 0 := by
  obtain ⟨x,hx,he⟩ := site_nonzero V hw
  obtain ⟨c,hc⟩ := simultaneously P T (fun _ : Fin r => x)
  refine ⟨x,hx,c,fun j => ⟨?_,hc j⟩⟩
  have ht := reduced_insert P S.reduce (fun _ : Fin r => x) c w j
  rw [read_integral] at ht
  exact ht.trans_ne he

theorem separates : ∃ i, ∃ x ∈ zeros V.ideal, ∃ y ∈ zeros V.ideal, x i ≠ y i := by
  obtain ⟨i,hi⟩ := V.varying
  obtain ⟨y,hy⟩ := exists_site V
  obtain ⟨x,hx,h⟩ := site_nonzero V (hi (y i))
  rw [_root_.map_sub,eval_X,eval_C,sub_ne_zero] at h
  exact ⟨i,x,hx,y,hy,h⟩

theorem off_diagonal (M : Model V P r κ) :
    ∃ i, Function.Injective (fun j : Fin r => M.A.poly (X (site P j i))) := by
  obtain ⟨i,x,hx,y,hy,h⟩ := separates V
  refine ⟨i,fun j k he => ?_⟩
  by_contra hn
  have ht : M.A.poly (X (site P j i) - X (site P k i)) ≠ 0 := by
    rw [M.lives]
    refine ⟨fun l => if l = j then x else y,0,fun l => ?_,?_⟩
    · by_cases hl : l = j <;> simp [hl,hx,hy]
    rw [read_integral]
    simp [put,site,Ne.symm hn,sub_ne_zero,h]
  exact ht (by rw [_root_.map_sub,sub_eq_zero]; exact he)

end BoxMoments.Families
