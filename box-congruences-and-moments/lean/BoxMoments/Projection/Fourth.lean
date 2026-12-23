module

public import BoxMoments.Projection.Classes
public import BoxMoments.Projection.Signs
public import BoxMoments.EdgeWidths.High

/-!
# The simultaneous cancellation at fifth powers

The reading and the marked grid are chosen before choosing a class.
All large classes with that signed target have a fixed input, a large
projection fibre or a projected polynomial piece.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Projection

open Triples Adelic Cycles Conflicts EdgeWidths Patch RationalData Reductions

variable {D : Layout} {q G k d : ℕ} [NeZero q] {c : Index → ZMod q}
  {s : Index → Finset ℤ} {H : Index → ℕ} {z : Index → ℤ}
  {N : Powers} {e : Copies} {α β : ℝ}

def Conclusion (N : Powers) (D : Layout) (s : Index → Finset ℤ) (c : Index → ZMod q)
    (e : Copies) (H : Index → ℕ) (G d : ℕ) (α β : ℝ) :=
  ∃ (t : Reading) (g : Grid), g.P = N.p ∧ g.S = N.s ∧ g.R = N.r ∧
    D.Live g (signed (sign t) c) ∧ Marked g (Grid.diagonal (Triples.read c e t)) ∧
    ∀ E ⊆ box s, g.Classes (E.image D.tuple) →
      (∀ x ∈ E, part (signed (sign t) c) univ x = Triples.read c e t) →
      (G:ℝ)^α ≤ E.card →
      Fixed E ∨ Reduced D g H (Grid.diagonal (Triples.read c e t)) E G d α β

theorem fifth (hr : Ready G k 3 d (α/2) β) (hg : 3 ≤ G)
    (hm : N.Orders D (indices c)) (hq : q = N.Q) (hf : Five N) (hn : q ≤ G^k)
    (hh : ∀ i, 0 < H i) (hw : ∀ J, size H J ≤ modulus c J)
    (hv : 8 * size H univ * G^4 ≤ q) (hs : ∀ i, s i ⊆ units q (z i) (H i))
    (h : Collision s c e) (hc : Conflict N c e)
    {u v w : ℕ} (hu : 0 < u) (hv' : 0 < v) (hw' : 0 < w)
    (hp : HasDepth c e N.p N.a u) (hl : HasDepth c e N.s N.b v)
    (hb : HasDepth c e N.r N.d w) :
    Conclusion N D s c e H G d α β := by
  obtain ⟨ho,ha,hb',hd⟩ := hf
  obtain ⟨t,ht,hs',hr'⟩ := fourth h hm hq ho hc hu hv' hw' hp hl hb
  let i : Mark N.a := ⟨1,by decide,by omega⟩
  let j : Mark N.b := ⟨1,by decide,by omega⟩
  let l : Mark N.d := ⟨1,by decide,by omega⟩
  let g := (hm.signed t).grid hq ho i j l
  have hP : g.P = N.p := pow_one _
  have hS : g.S = N.s := pow_one _
  have hR : g.R = N.r := pow_one _
  have hd' : Marked g (Grid.diagonal (Triples.read c e t)) := by
    constructor
    · rw [hP]
      change N.p^(N.a-1) = _
      rw [ha]
    · rw [hS]
      change N.s^(N.b-1) = _
      rw [hb']
    · rw [hR]
      change N.r^(N.d-1) = _
      rw [hd]
    · rw [hP]; exact Int.ofNat_dvd.mpr ht
    · rw [hS]; exact Int.ofNat_dvd.mpr hs'
    rw [hR]; exact Int.ofNat_dvd.mpr hr'
  have live := (hm.signed t).live hq ho i j l
  have cap := capacity (H := H) (hm.signed t) hq ho i j l (by rwa [signed_modulus])
  have vol : 8 * size H univ * G^4 ≤ g.DX*g.DY*g.DZ*(base g)^3 := by
    apply hv.trans_eq
    rw [hq,Powers.Q,Powers.M,Powers.L,Powers.R,ha,hb',hd,Grid.DX,Grid.DY,Grid.DZ,
      base,hP,hS,hR]
    ring
  exact ⟨t,g,hP,hS,hR,live,hd',fun _ he hc ht =>
    on_class hr hg live cap (((hm.signed t).size hq ho i j l).trans hn) vol hd' hh hs he hc ht⟩

end BoxMoments.Projection
