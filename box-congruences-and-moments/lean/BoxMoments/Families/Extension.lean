module

public import BoxMoments.Families.Product

/-!
# Descent from arbitrary extension points of the fibre

A nonempty principal open already contains a tuple of ground points.
This will apply even to a sequence of integral points with no bound
on the growth of its coordinates.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic Support

variable {S : Scale} {ι κ J L : Type*} [Field L] [Algebra S.ground L] (V : Fibre S ι)

def solution (x : ι → L) : Prop :=
  ∀ p ∈ V.ideal, eval₂Hom (algebraMap S.ground L) x p = 0

theorem extension {x : ι → L} (hx : solution V x) {p : MvPolynomial ι L}
    (hp : eval x p ≠ 0) :
    ∃ y ∈ zeros V.ideal, eval (algebraMap S.ground L ∘ y) p ≠ 0 :=
  descend (fun q h => hx _ (V.dense q h)) hp

theorem free {K : Type*} [Field K] [Infinite K] [Algebra K L] {p : MvPolynomial κ L}
    {c : κ → L} (hp : eval c p ≠ 0) : ∃ b, eval (algebraMap K L ∘ b) p ≠ 0 := by
  apply descend (Z := Set.univ) _ hp |>.imp (fun _ => And.right)
  intro q h
  have eq : q = 0 := MvPolynomial.funext (fun y => (h y trivial).trans (map_zero _).symm)
  rw [eq,map_zero]

theorem power [Fintype J] {x : J → ι → L} {c : κ → L}
    (hx : ∀ j, solution V (x j)) {p : MvPolynomial (Variables J ι κ) L}
    (hp : atTuple p x c ≠ 0) :
    ∃ (y : J → ι → S.ground) (b : κ → S.ground), (∀ j, y j ∈ zeros V.ideal) ∧
      atTuple p (fun j => algebraMap S.ground L ∘ y j) (algebraMap S.ground L ∘ b) ≠ 0 := by
  classical
  have step (s : Finset J) : ∃ v, (∀ j, j ∉ s → solution V (v j)) ∧
      atTuple p v c ≠ 0 ∧ ∀ j ∈ s, ∃ z ∈ zeros V.ideal, v j = algebraMap S.ground L ∘ z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,fun j _ => hx j,hp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v,hv,hp,he⟩ := ih
      obtain ⟨q,hq⟩ := section_site p v c i
      obtain ⟨z,hz,ht⟩ := extension V (hv i hi) (p := q) (by rwa [hq,Function.update_eq_self])
      rw [hq] at ht
      refine ⟨_,?_,ht,?_⟩
      · intro j hj
        rw [mem_insert,not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact hv j hj.2
      intro j hj
      by_cases e : j = i
      · subst j
        exact ⟨z,hz,Function.update_self ..⟩
      rw [Function.update_of_ne e]
      exact he _ ((mem_insert.mp hj).resolve_left e)
  obtain ⟨v,_,hn,he⟩ := step univ
  choose y hy eq using fun j => he j (mem_univ _)
  obtain ⟨q,hq⟩ := section_affine p v
  obtain ⟨b,hb⟩ := free (K := S.ground) (p := q) (c := c) (by rwa [hq])
  rw [hq,funext eq] at hb
  exact ⟨y,b,hy,hb⟩

end BoxMoments.Families
