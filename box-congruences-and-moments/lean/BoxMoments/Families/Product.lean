module

public import BoxMoments.Families.Scalars

/-!
# Intersecting principal opens on the relative power

Change one site at a time, keeping one nonvanishing condition on each
of two tuples. Once the sites agree, use the free affine parameters.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic Support

variable {S : Scale} {ι J κ : Type*} (V : Fibre S ι)

theorem exists_site : (zeros V.ideal).Nonempty := by
  by_contra hn
  exact V.prime.one_notMem (V.dense 1 fun x hx => (hn ⟨x,hx⟩).elim)

theorem site_nonzero {p : MvPolynomial ι S.ground} (hp : p ∉ V.ideal) :
    ∃ x ∈ zeros V.ideal, eval x p ≠ 0 := by
  by_contra! hn
  exact hp (V.dense p hn)

theorem site_meet {p q : MvPolynomial ι S.ground} {x y : ι → S.ground}
    (hx : x ∈ zeros V.ideal) (hy : y ∈ zeros V.ideal)
    (hp : eval x p ≠ 0) (hq : eval y q ≠ 0) :
    ∃ z ∈ zeros V.ideal, eval z p ≠ 0 ∧ eval z q ≠ 0 := by
  have hn : p*q ∉ V.ideal := fun h =>
    (V.prime.mem_or_mem h).elim (fun e => hp (hx p e)) (fun e => hq (hy q e))
  obtain ⟨z,hz,h⟩ := site_nonzero V hn
  rw [_root_.map_mul,mul_ne_zero_iff] at h
  exact ⟨z,hz,h⟩

theorem affine_meet {K : Type*} [Field K] [Infinite K] {p q : MvPolynomial κ K} {a b : κ → K}
    (hp : eval a p ≠ 0) (hq : eval b q ≠ 0) :
    ∃ c, eval c p ≠ 0 ∧ eval c q ≠ 0 := by
  by_contra! h
  have he : p*q = 0 := MvPolynomial.funext fun c => by
    rw [_root_.map_mul,map_zero]
    by_cases hh : eval c p = 0
    · rw [hh,zero_mul]
    rw [h c hh,mul_zero]
  exact (mul_eq_zero.mp he).elim (fun e => hp (by rw [e,map_zero]))
    (fun e => hq (by rw [e,map_zero]))

def survives (p : MvPolynomial (Variables J ι κ) S.ground) : Prop :=
  ∃ (x : J → ι → S.ground) (c : κ → S.ground), (∀ j, x j ∈ zeros V.ideal) ∧ atTuple p x c ≠ 0

theorem product [Fintype J] {p q : MvPolynomial (Variables J ι κ) S.ground}
    (hp : survives V p) (hq : survives V q) : survives V (p*q) := by
  classical
  obtain ⟨x,a,hx,h⟩ := hp
  obtain ⟨y,b,hy,k⟩ := hq
  have sync (s : Finset J) : ∃ v w, (∀ j, v j ∈ zeros V.ideal) ∧ (∀ j, w j ∈ zeros V.ideal) ∧
      atTuple p v a ≠ 0 ∧ atTuple q w b ≠ 0 ∧ ∀ j ∈ s, v j = w j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,y,hx,hy,h,k,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨v,w,hv,hw,hp,hq,he⟩ := ih
      obtain ⟨f,hf⟩ := section_site p v a i
      obtain ⟨g,hg⟩ := section_site q w b i
      obtain ⟨z,hz,hn,hm⟩ := site_meet V (hv i) (hw i)
        (p := f) (q := g) (by rwa [hf,Function.update_eq_self]) (by rwa [hg,Function.update_eq_self])
      rw [hf] at hn
      rw [hg] at hm
      refine ⟨Function.update v i z,Function.update w i z,?_,?_,hn,hm,?_⟩
      · intro j
        by_cases e : j = i <;> simp [e,hz,hv]
      · intro j
        by_cases e : j = i <;> simp [e,hz,hw]
      intro j hj
      by_cases e : j = i
      · simp [e]
      simp [e,he j ((mem_insert.mp hj).resolve_left e)]
  obtain ⟨v,w,hv,_,hp,hq,he⟩ := sync univ
  have hh : v = w := funext fun j => he j (mem_univ _)
  subst w
  obtain ⟨f,hf⟩ := section_affine p v
  obtain ⟨g,hg⟩ := section_affine q v
  obtain ⟨c,hc,hd⟩ := affine_meet (p := f) (q := g) (a := a) (b := b) (by rwa [hf]) (by rwa [hg])
  rw [hf] at hc
  rw [hg] at hd
  exact ⟨v,c,hv,by rw [atTuple,_root_.map_mul]; exact mul_ne_zero hc hd⟩

end BoxMoments.Families
