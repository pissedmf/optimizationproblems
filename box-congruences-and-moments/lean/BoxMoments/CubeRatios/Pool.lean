module

public import BoxMoments.CubeRatios.Roots

/-!
# Uniform finite sets of tags

One pair of quotient sets is used when the third degree doubles.
A second pair is used when the first two degrees double.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Finset Filter Patch

structure Outer (p : ℕ) where
  A : ZMod p
  B : ZMod p
  C : ZMod p

def Outer.swap {p : ℕ} (e : Outer p) : Outer p := ⟨e.B,e.A,e.C⟩

def Outer.factor {p : ℕ} (e : Outer p) (k : ℕ) :=
  (e.B^2*k)⁻¹*(e.C*e.A)

variable {p r s G d k X Y Z : ℕ} {α : ℝ}

def allowed (G p X Y : ℕ) (u : ZMod p) : Finset ℚ :=
  if X*Y*G ≤ p then values p X Y u else ∅

theorem ValuesBound.allowed_le (h : ValuesBound G k α) (hp : p.Prime) (hn : p ≤ G^k)
    (X Y : ℕ) (u : ZMod p) : ((allowed G p X Y u).card:ℝ) ≤ (G:ℝ)^α := by
  unfold allowed
  split
  · exact h hp hn ‹_› u
  rw [card_empty,Nat.cast_zero]
  positivity

theorem allowed_mem {u : ZMod p} {x y : ℤ}
    (hp : p.Prime) (hx : x.natAbs ≤ X) (hy : y.natAbs ≤ Y)
    (hu : IsUnit (x:ZMod p)) (hv : IsUnit (y:ZMod p))
    (he : (x:ZMod p) = u*(y:ZMod p)^2) (hh : X*Y*G ≤ p) :
    ratio 1 2 (x,y) ∈ allowed G p X Y u := by
  rw [allowed,ite_eq_left hh]
  exact mem_image_of_mem _ (in_pairs hp hx hy hu hv he)

variable [NeZero p] {a b : ZMod (p^2)} {A B : Finset ℚ}

def pool (a b : ZMod (p^2)) (A B : Finset ℚ) (f : ℚ → ℚ → ℚ) :=
  (A ×ˢ B).biUnion fun z => possible a b (f z.1 z.2)

theorem pool_le (hp : p.Prime) (ho : 2 < p) (ha : (A.card:ℝ) ≤ (G:ℝ)^α)
    (hb : (B.card:ℝ) ≤ (G:ℝ)^α) (f : ℚ → ℚ → ℚ) :
    ((pool a b A B f).card:ℝ) ≤ ((G:ℝ)^α)^2 * 4 := by
  have he : (pool a b A B f).card ≤ A.card*B.card*4 := by
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _ ∈ A ×ˢ B, 4)
    · exact sum_le_sum fun _ _ => possible_card hp ho
    rw [sum_const,smul_eq_mul,card_product]
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,sq]
  gcongr

theorem in_pool {z : ZMod (p^2)} {u v : ℚ} {x y : ℤ} {f : ℚ → ℚ → ℚ}
    (ha : u ∈ A) (hb : v ∈ B) (he : key x y = f u v) (h : Law a b z x y) :
    z ∈ pool a b A B f :=
  mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨ha,hb⟩,he ▸ mem_possible h⟩

def tags (G d X Y Z : ℕ) (a b : ZMod (p^2)) (L : Outer s) (R : Outer r) :=
  let D := 3*(d+1)
  pool a b
    (allowed G s (D*Z/(s*r)) (D*X) (L.factor r))
    (allowed G r (D*Z/(s*r)) (D*Y) (R.factor s)) (fun u v => u/v) ∪
  pool a b
    (allowed G s (D*X/s) (D*Z) (L.swap.factor 1))
    (allowed G r (D*Y/r) (D*Z) (R.swap.factor 1))
      (fun u v => ((r:ℚ)*v/((s:ℚ)*u))^2)

theorem tags_le (h : ValuesBound G k α) (hp : p.Prime) (ho : 2 < p)
    (hr : r.Prime) (hs : s.Prime) (hn : r ≤ G^k) (hm : s ≤ G^k)
    (L : Outer s) (R : Outer r) :
    ((tags G d X Y Z a b L R).card:ℝ) ≤ 8*((G:ℝ)^α)^2 := by
  have hu := h.allowed_le hs hm
  have hv := h.allowed_le hr hn
  unfold tags
  dsimp only
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add (pool_le hp ho (hu _ _ _) (hv _ _ _) _)
    (pool_le hp ho (hu _ _ _) (hv _ _ _) _)).trans
  exact le_of_eq (by ring)

end BoxMoments.CubeRatios
