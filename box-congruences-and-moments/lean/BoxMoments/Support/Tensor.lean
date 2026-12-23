module

public import BoxMoments.Support.Density
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tensor evaluation on a fixed support

Replace blocks successively inside a principal open. Each replacement
also avoids every site already selected. Additional affine parameters
are kept free until all the sites are fixed.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

variable {ι A K J κ : Type*}

abbrev Variables (J ι κ : Type*) := (J × ι) ⊕ κ

def assemble (x : J → ι → K) (a : κ → K) : Variables J ι κ → K :=
  Sum.elim (fun k => x k.1 k.2) a

def atTuple [CommSemiring K] (P : MvPolynomial (Variables J ι κ) K) (x : J → ι → K) (a : κ → K) :=
  eval (assemble x a) P

variable [Field K]

theorem substitute {τ : Type*} (P : MvPolynomial τ K) (g : τ → MvPolynomial ι K)
    (z : ι → K) : eval z (eval₂ C g P) = eval (fun j => eval z (g j)) P := by
  rw [eval_eval₂,show (eval z).comp C = RingHom.id K by ext; simp]
  rfl

theorem section_site [DecidableEq J] (P : MvPolynomial (Variables J ι κ) K)
    (x : J → ι → K) (a : κ → K) (j : J) :
    ∃ f : MvPolynomial ι K, ∀ z, eval z f = atTuple P (Function.update x j z) a := by
  let g : Variables J ι κ → MvPolynomial ι K :=
    Sum.elim (fun k => if k.1 = j then X k.2 else C (x k.1 k.2)) (fun i => C (a i))
  refine ⟨eval₂ C g P,fun z => ?_⟩
  rw [substitute,atTuple]
  congr 2
  funext u
  rcases u with ⟨l,i⟩|b
  · by_cases hl : l = j
    · subst l
      simp [g,assemble]
    simp [g,assemble,hl]
  simp [g,assemble]

theorem section_affine (P : MvPolynomial (Variables J ι κ) K) (x : J → ι → K) :
    ∃ f : MvPolynomial κ K, ∀ a, eval a f = atTuple P x a := by
  let g : Variables J ι κ → MvPolynomial κ K := Sum.elim (fun k => C (x k.1 k.2)) X
  refine ⟨eval₂ C g P,fun a => ?_⟩
  rw [substitute,atTuple]
  congr 2
  funext u
  rcases u with k|b <;> simp [g,assemble]

variable {S : Asymptotic.Scale} {E T V : GroupOf A} {t β : ℝ}
variable {R : Reading E ι K} [Nonempty A] [Fintype J]

theorem Stable.tensor (ht : Stable S R T t β) (hb : 0 ≤ β) (hv : Within V T)
    (he : R.relations V = R.relations T) {P : MvPolynomial (Variables J ι κ) K}
    {x : J → ι → K} (hx : ∀ j, x j ∈ Locus R T) {a : κ → K} (hp : atTuple P x a ≠ 0) :
    ∃ z : J → ℕ → A, (∀ j, On (z j) V) ∧ Function.Injective (R.value ∘ z) ∧
      atTuple P (R.value ∘ z) a ≠ 0 := by
  classical
  have step (s : Finset J) : ∃ y : J → ι → K, (∀ j, y j ∈ Locus R T) ∧ atTuple P y a ≠ 0 ∧
      (∀ j ∈ s, ∃ v, On v V ∧ R.value v = y j) ∧ Set.InjOn y s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hp,by simp,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨y,hy,hp',hz,hinj⟩ := ih
      obtain ⟨f,hf⟩ := section_site P y a j
      obtain ⟨v,hw,hv',ho⟩ := ht.dense hb he f (hy j)
        (by rw [hf,Function.update_eq_self]; exact hp') (s.image y)
      rw [hf] at hv'
      refine ⟨Function.update y j (R.value v),?_,hv',?_,?_⟩
      · intro l
        by_cases e : l = j
        · subst l
          rw [Function.update_self]
          exact in_locus (hw.mono hv)
        rw [Function.update_of_ne e]
        exact hy _
      · intro l hl
        by_cases e : l = j
        · subst l
          exact ⟨v,hw,by rw [Function.update_self]⟩
        rw [Function.update_of_ne e]
        exact hz l ((mem_insert.mp hl).resolve_left e)
      · intro b hba c hca hbc
        rcases mem_insert.mp hba with rfl|hbs <;> rcases mem_insert.mp hca with rfl|hcs
        · rfl
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hcs hj)] at hbc
          exact (ho (mem_image.mpr ⟨_,hcs,hbc.symm⟩)).elim
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hbs hj)] at hbc
          exact (ho (mem_image.mpr ⟨_,hbs,hbc⟩)).elim
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hbs hj),
            Function.update_of_ne (ne_of_mem_of_not_mem hcs hj)] at hbc
          exact hinj hbs hcs hbc
  obtain ⟨y,_,hp',hz,hi⟩ := step univ
  choose z hz heq using fun j => hz j (mem_univ _)
  have eq : R.value ∘ z = y := funext heq
  rw [coe_univ,Set.injOn_univ] at hi
  exact ⟨z,hz,eq.symm ▸ hi,by rw [eq]; exact hp'⟩

end BoxMoments.Support
