module

public import BoxMoments.Families.Germs

/-!
# Relations survive simultaneous specialization

If a putative exception is present at a large set of indices, its germ
gives an extension point on the same power of the generic fibre. Descend
one site at a time and then specialize the free coefficients.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Families

open Geometry Asymptotic Support

variable {S : Scale} {ι κ J : Type*} (V : Fibre S ι)

theorem descend_tuple [Fintype J] {p : MvPolynomial (Variables J ι κ) S.ground}
    {x : J → ι → Ambient} (hx : ∀ j, solution V (x j)) {c : κ → Ambient}
    (hp : eval₂Hom (algebraMap S.ground Ambient) (assemble x c) p ≠ 0) :
    survives V p := by
  let a := algebraMap S.ground Ambient
  have h : atTuple (map a p) x c ≠ 0 := by rwa [atTuple,eval_map]
  obtain ⟨y,b,hy,hb⟩ := power V hx h
  refine ⟨y,b,hy,fun he => hb ?_⟩
  have e := congrArg a he
  rw [atTuple,map_eval,Tests.assemble_comp,map_zero] at e
  exact e

theorem transfer [Fintype J] (p : MvPolynomial (Variables J ι κ) S.source)
    (hp : ¬survives V (map S.reduce p)) :
    ∀ᶠ i in U, ∀ (x : J → ι → ℤ) (c : κ → ℤ), (∀ j, V.contains i (x j)) →
      atTuple (specialize p i) x c = 0 := by
  by_contra hn
  have h : ∀ᶠ i in U, ∃ z : (J → ι → ℤ) × (κ → ℤ),
      (∀ j, V.contains i (z.1 j)) ∧ atTuple (specialize p i) z.1 z.2 ≠ 0 := by
    apply Ultrafilter.frequently_iff_eventually.mp
    exact fun he => hn (he.mono (fun _ hi x c hx => Classical.byContradiction (fun hne => hi ⟨(x,c),hx,hne⟩)))
  obtain ⟨z,hz⟩ := Asymptotic.select h
  let a := Int.castRingHom Geo
  let x j := germ a (fun i => (z i).1 j)
  let c := germ a (fun i => (z i).2)
  have hx (j) : solution V (x j) := solution_germ _ (hz.mono (fun _ hh => hh.1 j))
  apply hp
  apply descend_tuple V hx (c := c)
  have he : assemble x c = germ a (fun i => assemble (z i).1 (z i).2) := by
    funext k
    cases k <;> rfl
  rw [he]
  intro h0
  obtain ⟨i,hi,hi'⟩ := (hz.and ((integral_germ _ p).mp h0)).exists
  exact hi.2 hi'

end BoxMoments.Families
