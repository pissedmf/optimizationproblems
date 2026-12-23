module

public import BoxMoments.Cycles.Labels

/-!
# Recovering the joint input classes from edge labels
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset Pairing Triples Adelic Reductions

variable {p P M q : ℕ} {a b c : ZMod q} {d : ℤ} {e : Link p P M}

theorem lift_unit (_he : e.Fits a b c) (hd : P ∣ M)
    {u : ZMod q} (hu : IsUnit (d:ZMod p)) (hv : d = u.val) :
    IsUnit (red P u) := by
  rw [hv,Int.cast_natCast,ZMod.isUnit_iff_coprime] at hu
  rw [red,ZMod.isUnit_iff_coprime]
  by_contra h
  obtain ⟨l,hl,ht,hl'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,ht,dvd_of_eq (e.only l hl (hl'.trans hd))⟩) hu

theorem edge_class [NeZero q] {x y : ℤ} {w : ZMod q}
    (he : e.Fits a b c) (hd : P ∣ M) (hu : IsUnit (d:ZMod p)) (hv : d = w.val)
    (hx : IsUnit (x:ZMod q)) (hy : IsUnit (y:ZMod q))
    (hm : red P (reciprocal w x) = red P (reciprocal w y)) :
    (P:ℤ) ∣ x-y :=
  (input_label ((dvd_mul_right _ M).trans he.divides) (lift_unit he hd hu hv) hy hx).mp hm.symm

namespace Layout

variable {D : Layout} {g : Grid} {c : Index → ZMod q} {s : Index → Finset ℤ}
  {A : Periods.Triple → Prop} {l m : Labels g} {E : Finset Point}

structure Live (D : Layout) (g : Grid) (c : Index → ZMod q) : Prop where
  fits : g.Fits (c D.i) (c D.j) (c D.k)
  markP : g.P ∣ g.M
  markR : g.R ∣ g.N
  markS : g.S ∣ g.L

theorem Live.classes [NeZero q] (h : D.Live g c)
    (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i:ZMod q)) :
    g.Classes ((D.pieces g c s A l m).image D.tuple) := by
  have hp := h.fits.core
  have hs := h.fits.left
  have hr := h.fits.right
  constructor <;> intro x hx y hy <;>
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx <;> obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy <;>
    obtain ⟨ha,_,h₁,h₂,h₃⟩ := mem_piece.mp hX <;>
    obtain ⟨hb,_,h₄,h₅,h₆⟩ := mem_piece.mp hY
  · rw [Grid.DX,Nat.cast_mul]
    obtain ⟨ha',hb'⟩ := Prod.mk.inj (h₁.trans h₄.symm)
    exact g.ps.isCoprime.mul_dvd
      (edge_class hp h.markP g.core.left hp.first (hu X ha D.i) (hu Y hb D.i) ha')
      (edge_class hs h.markS g.left.left hs.first (hu X ha D.i) (hu Y hb D.i) hb')
  · rw [Grid.DY,Nat.cast_mul]
    obtain ⟨ha',hb'⟩ := Prod.mk.inj (h₂.trans h₅.symm)
    exact g.pr.isCoprime.mul_dvd
      (edge_class hp h.markP g.core.right hp.second (hu X ha D.j) (hu Y hb D.j) (neg_injective ha'))
      (edge_class hr h.markR g.right.left hr.first (hu X ha D.j) (hu Y hb D.j) hb')
  rw [Grid.DZ,Nat.cast_mul]
  obtain ⟨ha',hb'⟩ := Prod.mk.inj (h₃.trans h₆.symm)
  exact g.sr.isCoprime.mul_dvd
    (edge_class hs h.markS g.left.right hs.second (hu X ha D.k) (hu Y hb D.k) ha')
    (edge_class hr h.markR g.right.right hr.second (hu X ha D.k) (hu Y hb D.k) hb')

end Layout

end BoxMoments.Cycles
