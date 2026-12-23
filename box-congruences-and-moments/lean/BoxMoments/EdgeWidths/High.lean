module

public import BoxMoments.EdgeWidths.Level

/-!
# Fifth powers with two specified depth-two cancellations

The smaller of the two primes is taken at the central edge.
The other prime reaches the improved leading-product exponent.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts RationalData

variable {N : Powers} {D : Layout} {H : Index → ℕ} {G k q j : ℕ} [NeZero q]
  {c : Index → ZMod q} {s : Index → Finset ℤ} {z : Index → ℤ} {K : ℝ} {F : Finset Copies}

def Five (N : Powers) := N.Odd ∧ N.a = 5 ∧ N.b = 5 ∧ N.d = 5

def Depths (N : Powers) (c : Index → ZMod q) (e : Copies) (j : ℕ) :=
  Conflict N c e ∧ HasDepth c e N.p N.a 2 ∧ HasDepth c e N.s N.b j ∧ HasDepth c e N.r N.d 2

theorem high (hm : N.Orders D (indices c)) (hq : q = N.Q) (hb : Five N) (hc : N.p < N.r)
    (hh : Supply G k H K) (hn : q ≤ G^k) (hv : 8 * size H univ * G^4 ≤ q)
    (hs : ∀ i, s i ⊆ units q (z i) (H i)) (h : ∀ J, size H J ≤ modulus c J)
    (hu : Uniform c s) (he : F ⊆ equalPairs (box s) (part c univ))
    (hj : j = 1 ∨ j = 2) (hf : ∀ e ∈ F, Depths N c e j) (V : Index → ℤ → ℂ) :
    cross F (tensor V) (tensor V) ≤ 4 * (K^2 * weightMass s V) := by
  obtain ⟨ho,ha,hl,hr⟩ := hb
  let u : Mark N.a := ⟨2,by decide,by omega⟩
  let v : Mark N.b := ⟨j,by omega,by omega⟩
  let w : Mark N.d := ⟨2,by decide,by omega⟩
  refine transfer hm hq ho u v w hh hn hs h he ?_ ?_ V
  · intro e hx
    have hp : Collision s c e := ⟨hu,on_units hs,he hx⟩
    obtain ⟨ht,h₁,h₂,h₃⟩ := hf e hx
    exact hp.forced hm hq ho ht u.pos v.pos w.pos h₁ h₂ h₃
  intro t
  let g := (hm.signed t).grid hq ho u v w
  have hw : ∀ J, size H J ≤ modulus (signed (sign t) c) J := by rwa [signed_modulus]
  have hc' := capacity (hm.signed t) hq ho u v w hw
  rw [hq,Powers.Q,Powers.M,Powers.L,Powers.R,ha,hl,hr] at hv
  have hg : g.Fifth (N.s^(5-2*j)) := by
    refine ⟨hc,rfl,rfl,?_,?_,?_⟩
    · change N.p^(N.a-2) = N.p^3
      rw [ha]
    · change N.r^(N.d-2) = N.r^3
      rw [hr]
    rcases hj with hj|hj
    · left
      change N.s^j = N.s ∧ N.s^(N.b-j) = N.s^4 ∧ N.s^(5-2*j) = N.s^3
      rw [hj,hl,pow_one]
      exact ⟨rfl,rfl,rfl⟩
    right
    change N.s^j = N.s^2 ∧ N.s^(N.b-j) = N.s^3 ∧ N.s^(5-2*j) = N.s
    rw [hj,hl]
    exact ⟨rfl,rfl,pow_one _⟩
  exact ⟨g.UnitSides,fifth_tile hg hc' hh.pos hv,fun _ _ h' => h'.unitSides hm hq rfl rfl⟩

end BoxMoments.EdgeWidths
