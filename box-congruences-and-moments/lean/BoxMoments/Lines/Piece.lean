module

public import BoxMoments.Lines.Path
public import BoxMoments.Projection.Usable

/-!
# An integral linear piece on a large projection fibre
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Lines

open Periods Patch Projection

variable {J : Projection.System} {E : Points} {a v : Triple} {T : Finset ℤ}

abbrev F (J : Projection.System) (E : Points) := Piece J.a J.c.swap J.b E 1

theorem produce (h : J.On E) (ht : T.Nonempty) (hi : Set.InjOn (path a v) T)
    (he : ∀ t ∈ T, path a v t ∈ E) :
    ∃ W : F J E, T.card ≤ J.N.divisors.card * W.nodes.card := by
  obtain ⟨z,hz⟩ := ht
  obtain ⟨U,hu,⟨x,hx⟩,hc,hh⟩ := group J.pos (show T.Nonempty from ⟨z,hz⟩) z
  let f (i : Triple → ℤ) := linear (i a) (i v) x (step U x)
  have val (t : ℤ) (ht : t ∈ U) :
      param3 (f one) (f two) (f three) (reindex U x t) = path a v t := by
    simp only [f,param3,recover _ _ _ ht,path]
  refine ⟨⟨f one,f two,f three,U.image (reindex U x),?_,?_,degree ..,degree ..,degree ..,
    ?_,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    rw [val t ht]
    exact he t (hu ht)
  · intro i hi' j hj' he'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi'
    obtain ⟨u,hw,rfl⟩ := mem_image.mp hj'
    rw [val t ht,val u hw] at he'
    exact congrArg (reindex U x) (hi (hu ht) (hu hw) he')
  · exact restrict_edge J.a _ _ _ _ J.hm (h.a _ (he z hz))
      (fun t ht => h.a _ (he t (hu ht))) hx (fun y hy =>
        hh J.m (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) y hy x hx)
  · apply (J.c.swap_iff _ _).mpr
    exact restrict_edge J.c _ _ _ _ J.hl (h.c _ (he z hz))
      (fun t ht => h.c _ (he t (hu ht))) hx (fun y hy =>
        hh J.l (dvd_mul_left _ _) y hy x hx)
  · exact restrict_edge J.b _ _ _ _ J.hn (h.b _ (he z hz))
      (fun t ht => h.b _ (he t (hu ht))) hx (fun y hy =>
        hh J.n (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) y hy x hx)
  · change T.card ≤ J.N.divisors.card * (U.image (reindex U x)).card
    rwa [card_image_of_injOn (reindex_inj _ _)]

theorem fibre (D : Projection.Basis v) (p : ℤ × ℤ) (h : J.On E)
    (he : (E.filter (fun x => D.project x = p)).Nonempty) :
    ∃ W : F J E, (E.filter (fun x => D.project x = p)).card ≤
      J.N.divisors.card * W.nodes.card := by
  let A := E.filter (fun x => D.project x = p)
  let a := D.lift p 0
  have hp (t : ℤ) : path a v t = D.lift p t := by
    simp [a,Projection.Basis.lift,path,one,two,three]
  have hi (x : Triple) (hx : x ∈ A) : path a v (dot D.t x) = x := by
    rw [hp,← (mem_filter.mp hx).2,D.lift_project]
  have hA : Set.InjOn (dot D.t) A := by
    intro x hx y hy heq
    exact (hi x hx).symm.trans ((congrArg (path a v) heq).trans (hi y hy))
  have hl : Function.LeftInverse (dot D.t) (path a v) := by
    intro t
    rw [hp]
    exact (D.project_lift p t).2
  obtain ⟨W,hw⟩ := produce h (he.image (dot D.t)) hl.injective.injOn (by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [hi x hx]
    exact (mem_filter.mp hx).1)
  rw [card_image_of_injOn hA] at hw
  exact ⟨W,hw⟩

end BoxMoments.Lines
