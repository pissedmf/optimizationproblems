module

public import BoxMoments.Reductions.CubeProfile
public import BoxMoments.Triangles.Fourth
public import BoxMoments.Triangles.Fifth

/-!
# Fixed-class bounds for fourth and fifth powers

The deeper fifth-power argument only needs the two outer targets to be units.
The central mixed coefficient does not enter its count.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions.Grid

open Periods Periods.Triangle CubeRatios Finset

def Shallow (g : Grid) (t : Triple) :=
  (∃ w : ℤ, one t = (g.p:ℤ)*w ∧ IsUnit (w:ZMod g.p)) ∧ g.UnitSides t

structure Fourth (g : Grid) (u v : ℕ) : Prop where
  p : g.P = g.p
  r : g.R = g.r
  s : g.S = g.s
  M : g.M = g.p^3
  L : g.L = g.s*u
  N : g.N = g.r*v
  lenL : u = g.s ∨ u = g.s^2
  lenR : v = g.r ∨ v = g.r^2

structure Fifth (g : Grid) (u : ℕ) : Prop where
  smaller : g.p < g.r
  p : g.P = g.p^2
  r : g.R = g.r^2
  M : g.M = g.p^3
  N : g.N = g.r^3
  side : (g.S = g.s ∧ g.L = g.s^4 ∧ u = g.s^3) ∨ (g.S = g.s^2 ∧ g.L = g.s^3 ∧ u = g.s)

variable {g : Grid} {E : Points} {X Y Z G k d u v : ℕ} {α : ℝ}
  {γ : Type*} [DecidableEq γ] [Fintype γ] {z : Triple → γ}
  {I J K : Finset ℤ}

theorem from_sites (hr : Ready G k d α) (hb : g.Region E X Y Z)
    {A : Triple → Prop} (hz : g.Targets E z A)
    (hs : ∀ {t x : Triple} (h : g.At t x), A t → ∀ {U : Points},
      h.triangle.Sites U X Y Z → (U.card:ℝ) < (G:ℝ)^(α/4))
    (he : E ⊆ I ×ˢ (J ×ˢ K)) (w b a : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight b a)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J b * twoNorm K a)) := by
  refine CubeRatios.count hr he (fun i => ?_) w b a
  rcases (fibre E z i).eq_empty_or_nonempty with hf|⟨x,hx⟩
  · rw [hf,card_empty,Nat.cast_zero]; positivity
  have hm : fibre E z i ⊆ E := filter_subset _ _
  obtain ⟨t,ht,hw⟩ := hz.fibre hm hx (v := i) (fun _ hy => (mem_filter.mp hy).2)
  have hu := hb.subset hm
  have hh := hs (hw x hx) ht ((hw x hx).sites hu hx hw)
  rw [card_image_of_injOn (hu.classes.inj hx)] at hh
  exact hh.le

theorem Fourth.reduced (hc : g.Fourth u v) {t x : Triple} (h : g.At t x)
    (ht : g.Shallow t) : h.triangle.Fourth g.p g.r g.s u v := by
  obtain ⟨⟨w,hw,hj⟩,hl,hm⟩ := ht
  refine ⟨hc.M,hc.L,hc.N,?_,?_,?_,hc.lenL,hc.lenR⟩
  · have hu := h.coreBase.lifted hw hj
    rw [show g.p^2 = g.P*g.p by rw [hc.p,sq]]
    exact hu
  · nth_rw 2 [← hc.s]
    exact h.leftBase.mixed hl
  nth_rw 2 [← hc.r]
  exact h.rightBase.mixed hm

theorem Fourth.profile (hc : g.Fourth u v) (hr : Ready G k d α) (hn : g.size ≤ G^k)
    (hb : g.Region E X Y Z) (hw : Triangle.Fourth.Chosen g.p g.r g.s u v X Y Z)
    (hv : X*Y*Z*G^4 ≤ g.p^2*u*v) (hz : g.Targets E z g.Shallow)
    (he : E ⊆ I ×ˢ (J ×ˢ K)) (w b a : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight b a)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J b * twoNorm K a)) :=
  from_sites hr hb hz (fun {_ _} h ht {_} hs =>
    (hc.reduced h ht).few hr.triangles hn hs hw hv) he w b a

theorem Fifth.profile (hc : g.Fifth u) (hr : Ready G k d α) (hn : g.size ≤ G^k)
    (hb : g.Region E X Y Z) (hv : X*Y*Z*G^4 ≤ g.p*g.r*u) (hz : g.Targets E z g.UnitSides)
    (he : E ⊆ I ×ˢ (J ×ˢ K)) (w b a : ℤ → ℂ) :
    profNorm E z (pairWeight w (pairWeight b a)) ≤
      (G:ℝ)^α * (twoNorm I w * (twoNorm J b * twoNorm K a)) := by
  refine from_sites hr hb hz ?_ he w b a
  intro t x h ht U hs
  have hi : h.triangle.Fifth g.p g.r := by
    refine ⟨g.core.prime,hc.smaller,hc.M,hc.N,?_⟩
    rw [← hc.r]
    exact h.rightBase.mixed ht.2
  have hg : 0 < G := by have := hr.large; omega
  have hl : h.triangle.left.Mixed g.s g.S := h.leftBase.mixed ht.1
  rcases hc.side with ⟨he,hm,rfl⟩|⟨he,hm,rfl⟩
  · rw [he] at hl
    exact hi.shallow hl hm hr.triangles hn hs hg hv
  rw [he] at hl
  exact hi.deep hl hm hr.triangles hn hs hg hv

end BoxMoments.Reductions.Grid
