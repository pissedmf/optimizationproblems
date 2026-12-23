module

public import BoxMoments.Reductions.Residues

/-!
# Cube equations in the original variables

The central tag is constant in each target fibre and both outer
coefficient triples are fixed across target fibres.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Reductions.Grid

open Periods Periods.Triangle Patch CubeRatios Finset

structure Cubic (g : Grid) : Prop where
  pr : g.p ≤ g.r
  ps : g.p ≤ g.s
  p : g.P = g.p
  r : g.R = g.r
  s : g.S = g.s
  M : g.M = g.p^2
  L : g.L = g.s^2
  N : g.N = g.r^2

def UnitSides (g : Grid) (t : Triple) :=
  IsUnit (two t:ZMod g.s) ∧ IsUnit (three t:ZMod g.r)

def Cancelled (g : Grid) (t : Triple) :=
  (g.p:ℤ) ∣ one t ∧ g.UnitSides t

def coeffA (g : Grid) := (g.core.c:ZMod (g.p^2))*(g.S:ZMod (g.p^2))
def coeffB (g : Grid) := -((g.core.f:ZMod (g.p^2))*(g.R:ZMod (g.p^2)))

variable {g : Grid} {x y t : Triple} {E : Points}

theorem unit2 {p : ℕ} {a : ℤ} (h : IsUnit (a:ZMod p)) : IsUnit (a:ZMod (p^2)) := by
  rw [Pairing.unit_iff] at h ⊢
  exact h.pow_right _

theorem Cubic.reduced (hc : g.Cubic) (h : g.At t x) (ht : g.Cancelled t) :
    h.triangle.Cubes g.p g.r g.s := by
  refine ⟨g.core.prime,hc.pr,hc.ps,hc.M,hc.L,hc.N,?_,?_,?_⟩
  · change (↑(g.p^2):ℤ) ∣ (g.P:ℤ)*(-(one t*g.S*g.R))
    rw [hc.p,Nat.cast_pow,sq]
    exact mul_dvd_mul (dvd_refl _) (dvd_neg.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht.1 _) _))
  · nth_rw 2 [← hc.s]
    exact h.leftBase.mixed ht.2.1
  nth_rw 2 [← hc.r]
  exact h.rightBase.mixed ht.2.2

theorem At.phase2 (h : g.At t x) :
    EqualAt (g.p^2) g.core.c g.core.f (one t) (one x) (two x) :=
  h.core.relation.down (by rw [sq]; exact Nat.mul_dvd_mul g.core.mark g.core.remaining)

theorem At.direction (h : g.At t x) :
    Direction h.triangle.center g.coeffA g.coeffB (label g.p x) := by
  have hs : IsUnit ((g.S:ℤ):ZMod g.p) := by
    rw [Int.cast_natCast,ZMod.isUnit_iff_coprime]
    exact h.coreBase.unitD
  simpa only [Int.cast_natCast,coeffA,coeffB,label] using
    CubeRatios.direction (e := h.triangle.center) (L := g.S) (R := g.R) h.phase2
      (unit2 h.core.left) (unit2 h.core.right) (unit2 g.core.left) (unit2 hs) rfl rfl

theorem Classes.same_tag (h : g.Classes E) (hx : x ∈ E) (hy : y ∈ E)
    (hu : g.At t x) (hv : g.At t y) (ht : g.Cancelled t) :
    label g.p x = label g.p y :=
  one_tag hu.phase2 hv.phase2 (unit2 g.core.left) (unit2 hu.core.left) (unit2 hv.core.left)
    ht.1 ((Int.ofNat_dvd.mpr (g.core.mark.trans (dvd_mul_right _ _))).trans (h.second _ hx _ hy))

variable {γ : Type*}

def Targets (g : Grid) (E : Points) (z : Triple → γ) (A : Triple → Prop) :=
  ∀ x ∈ E, ∃ t, A t ∧ ∀ y ∈ E, z y = z x → g.At t y

theorem Targets.at_site {z : Triple → γ} {A : Triple → Prop} (h : g.Targets E z A)
    (hx : x ∈ E) : ∃ t, A t ∧ g.At t x := by
  obtain ⟨t,ht,he⟩ := h _ hx
  exact ⟨t,ht,he _ hx rfl⟩

theorem Targets.fibre {z : Triple → γ} {A : Triple → Prop} (h : g.Targets E z A)
    {U : Points} (hs : U ⊆ E) (hx : x ∈ U) {v : γ} (hf : ∀ y ∈ U, z y = v) :
    ∃ t, A t ∧ ∀ y ∈ U, g.At t y := by
  obtain ⟨t,ht,he⟩ := h x (hs hx)
  exact ⟨t,ht,fun y hy => he y (hs hy) ((hf y hy).trans (hf x hx).symm)⟩

end BoxMoments.Reductions.Grid
