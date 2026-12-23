module

public import BoxMoments.Triangles.Mixed

/-!
# Extraction at three cubes

The central prime is the least one. The product needed for the
fixed-coordinate argument still holds at every edge, even though
the central linear equation forces no leading divisor by itself.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {E : Points} {p r s X Y Z G k d : ℕ} {α : ℝ}

structure Cubes (T : Triangle) (p r s : ℕ) : Prop where
  prime : p.Prime
  pr : p ≤ r
  ps : p ≤ s
  M : T.M = p^2
  L : T.L = s^2
  R : T.R = r^2
  flat : (↑(p^2):ℤ) ∣ T.center.C
  left : T.left.Mixed s s
  right : T.right.Mixed r r

namespace Cubes

theorem prices (h : T.Cubes p r s) : T.Prices 1 s r := by
  have hs := h.left.prime.pos
  have hr := h.right.prime.pos
  have hd {u : ℕ} : u ∣ u^2 := dvd_pow_self _ (by decide)
  exact ⟨by decide,hs,hr,one_dvd _,by rw [h.L]; exact hd,by rw [h.R]; exact hd,
    Edge.one_price _,h.left.price (h.L.trans (sq _)) hs hd,
    h.right.price (h.R.trans (sq _)) hr hd⟩

theorem short (h : T.Cubes p r s) (hg : 0 < G)
    (hv : X*Y*Z*G^4 ≤ p*r*s) : T.Short X Y Z G := by
  apply short_of_area hg
  rw [N,h.M,h.L,h.R]
  exact (Nat.pow_le_pow_left hv _).trans_eq (by ring)

theorem budget (h : T.Cubes p r s) (hv : X*Y*Z*G^4 ≤ p*r*s) :
    T.Budget X Y Z G := by
  have hp := h.prime.pos
  have hr := h.right.prime.pos
  have hs := h.left.prime.pos
  have h₁ : p ≤ s*r := h.ps.trans (Nat.le_mul_of_pos_right _ hr)
  have hp' : p ≤ p^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hp
  have hr' : r ≤ r^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hr
  have hs' : s ≤ s^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hs
  refine ⟨⟨1,by decide,one_dvd _,Edge.one_price _,?_⟩,
    ⟨r,hr,h.prices.rd,h.prices.right,?_⟩,
    ⟨s,hs,h.prices.ld,Edge.Price.reverse h.prices.left,?_⟩⟩
  · rw [h.L,h.R]
    apply hv.trans
    exact (Nat.mul_le_mul_right s (Nat.mul_le_mul_right r h₁)).trans_eq (by ring)
  · change Y*Z*X*G^4 ≤ r*T.M*T.L
    rw [h.M,h.L]
    have ht := hv.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r hp') hs')
    convert! ht using 1 <;> ring
  change Z*X*Y*G^4 ≤ s*T.R*T.M
  rw [h.M,h.R]
  have ht := hv.trans (Nat.mul_le_mul_right s (Nat.mul_le_mul hp' hr'))
  convert! ht using 1 <;> ring

end Cubes

def total (W : T.Curve E d) :=
  W.X.leadingCoeff.natAbs * W.Y.leadingCoeff.natAbs * W.Z.leadingCoeff.natAbs

structure Record (T : Triangle) (E : Points) (d p r s X Y Z : ℕ) where
  V : T.Curve E d
  moves : Moving V
  many : d < V.nodes.card
  boundX : V.X.leadingCoeff.natAbs ≤ 3*(d+1)*X
  boundY : V.Y.leadingCoeff.natAbs ≤ 3*(d+1)*Y
  boundZ : V.Z.leadingCoeff.natAbs ≤ 3*(d+1)*Z
  divisor : r*s ∣ total V
  small : ∀ i ∈ V.nodes, ∀ j ∈ V.nodes, total V*((i-j).natAbs+1)^3 < p*r*s

theorem record_of_moving {V : T.Curve E d} (h : T.Cubes p r s)
    (hb : T.Sites E X Y Z) (hv : X*Y*Z*G^4 ≤ p*r*s) (hg : 3*(d+1) < G)
    (hm : Moving V) (hc : d < V.nodes.card) :
    Nonempty (Record T E d p r s X Y Z) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.nodes.card by omega)
  have hx : Spread V.nodes (fun i => V.X.eval i) X := hb.box.first.pull _ V.point
  have hy : Spread V.nodes (fun i => V.Y.eval i) Y := hb.box.second.pull _ V.point
  have hz : Spread V.nodes (fun i => V.Z.eval i) Z := hb.box.third.pull _ V.point
  refine ⟨⟨V,hm,hc,?_,?_,?_,?_,?_⟩⟩
  · simpa using hx.leading hm.x V.first hc hi hi
  · simpa using hy.leading hm.y V.second hc hi hi
  · simpa using hz.leading hm.z V.third hc hi hi
  · simpa only [total,one_mul,mul_comm s r] using h.prices.dvd hm
  intro x h₁ y h₂
  apply (hm.product hb.box hc h₁ h₂).trans_lt
  apply lt_of_lt_of_le _ hv
  rw [mul_comm _ (G^4),← mul_assoc,← mul_assoc]
  have hp := hb.x
  have hq := hb.y
  have hr := hb.z
  gcongr
  exact (Nat.pow_lt_pow_left hg (by decide : (3:ℕ) ≠ 0)).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))

def CubeExtraction (G k d : ℕ) (α : ℝ) :=
  ∀ {T : Triangle} {p r s X Y Z : ℕ} {E : Points}, T.Cubes p r s → T.N ≤ G^k →
    T.Sites E X Y Z → X*Y*Z*G^4 ≤ p*r*s → (G:ℝ)^α ≤ E.card →
    Nonempty (Record T E d p r s X Y Z)

theorem cubes (h : ∀ d, IntegralSupply d) (hk : 0 < k) (ha : 0 < α) :
    ∃ d, 1 ≤ d ∧ ∀ᶠ G in atTop, CubeExtraction G k d α := by
  obtain ⟨d,δ,hd,hδ,he⟩ := short h hk ha
  refine ⟨d,hd,?_⟩
  filter_upwards [he,card_threshold hδ d,fixed_bound (h 2) hk (half_pos hδ),
    eventually_gt_atTop (3*(d+1))] with G ht hc hf hg
  intro T p r s X Y Z E hu hn hs hv hE
  have hb := hu.budget hv
  obtain ⟨V,hV⟩ := ht hn hs hb (hu.short (by omega) hv) hE
  have hG : (1:ℝ) < G := by exact_mod_cast (show 1 < G by omega)
  have hm : Moving V := (light hf hn hs hb).moving
    ((Real.rpow_lt_rpow_of_exponent_lt hG (half_lt_self hδ)).trans_le hV)
  exact record_of_moving hu hs hv hg hm (hc _ hV)

end BoxMoments.Periods.Triangle
