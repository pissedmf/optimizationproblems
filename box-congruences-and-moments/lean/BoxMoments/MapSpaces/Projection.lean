module

public import BoxMoments.MapSpaces.Recover

/-!
# The recovery morphism into a product of pole spaces

Given the pole bounds, the regular samples and the distinguishing
coordinates, construct the map used in the dimension argument. Only
membership in the target loci depends on the equations under study.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.MapSpaces

open Poles Dimension Deformations

variable {k F ι α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {T : Uniformizers C} {A : Affine k} {P : Profile}
    {e f r : ℕ} {H : Fin r → ι → α →₀ ℕ} {D : Cut A P e f}

structure Readout (T : Uniformizers C) (D : Cut A P e f)
    (H : Fin r → ι → α →₀ ℕ) where
  x : A.Point → Fin r → ι → F
  bounded : ∀ z, D.Meets z → ∀ j i, C.bounded (H j i) (x z j i)
  samples : ∀ j, Samples T (H j) (fun z => x z j)
  distinguish : ∀ z w, D.Meets z → D.Meets w → x z = x w → z = w

namespace Readout

variable (L : Readout T D H) (W : ∀ j, Frame C (H j))

def sites (z : Fin A.m → k) (j : Fin r) : Variables (W j).n → k := by
  classical
  exact if h : z ∈ MvPolynomial.zeroLocus k A.I then
    pack ((W j).vector (L.x ⟨z,h⟩ j)) else 0

theorem at_site (z : A.Point) (j : Fin r) :
    L.sites W z.val j = pack ((W j).vector (L.x z j)) := by
  rw [sites,dite_eq_left z.property]

theorem read (z : A.Point) (hz : D.Meets z) (j : Fin r) (i : ι) :
    ((W j).coordinate i (L.sites W z.val j)).val = L.x z j i := by
  rw [L.at_site,(W j).recombine]
  exact (W j).value_eq (L.bounded z hz j) i

theorem inj : Set.InjOn (L.sites W) D.chart.family.locus := by
  intro x hx y hy h
  apply congrArg Subtype.val (L.distinguish ⟨x,hx.1⟩ ⟨y,hy.1⟩ (D.meets hx) (D.meets hy) _)
  funext j i
  rw [← L.read W _ (D.meets hx),← L.read W _ (D.meets hy)]
  exact congrArg (fun a => ((W j).coordinate i (a j)).val) h

def recovery (V : ∀ j, Set (Variables (W j).n → k))
    (h : ∀ z, D.Meets z → ∀ j, pack ((W j).vector (L.x z j)) ∈ V j) :
    Recovery D.chart.family V (fun j => pack ((W j).vector (L.x A.origin j))) where
  sites := L.sites W
  initial := funext (L.at_site W A.origin)
  image z hz j := (L.at_site W ⟨z,hz.1⟩ j).symm ▸ h _ (D.meets hz) j
  separate j := (L.samples j).separate D (W j) (fun z => L.sites W z j)
    (fun z hz => L.read W z hz j)
  determine := L.inj W

end Readout

end BoxMoments.MapSpaces
