module

public import BoxMoments.Triangles.Short

/-!
# Excluding a moving triple by its top coefficients
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {E : Points} {X Y Z d G k m l r : ℕ} {M α β : ℝ}

structure Moving (V : T.Curve E d) : Prop where
  x : 0 < V.X.natDegree
  y : 0 < V.Y.natDegree
  z : 0 < V.Z.natDegree

theorem Light.moving (h : Light E M) {V : T.Curve E d} (hc : M < V.nodes.card) :
    Moving V := by
  exact ⟨FibreBound.moving (P := V.X) (h.x.pull (param3 V.X V.Y V.Z) V.point V.inj) hc,
    FibreBound.moving (P := V.Y) (h.y.pull (param3 V.X V.Y V.Z) V.point V.inj) hc,
    FibreBound.moving (P := V.Z) (h.z.pull (param3 V.X V.Y V.Z) V.point V.inj) hc⟩

theorem Moving.product {V : T.Curve E d} (hv : Moving V)
    (h : Box E X Y Z) (hs : d < V.nodes.card) {i j : ℤ} (hi : i ∈ V.nodes)
    (hj : j ∈ V.nodes) :
    V.X.leadingCoeff.natAbs*V.Y.leadingCoeff.natAbs*V.Z.leadingCoeff.natAbs*
      ((i-j).natAbs+1)^3 ≤ (3*(d+1))^3*X*Y*Z := by
  have hx : Spread V.nodes (fun i => V.X.eval i) X := h.first.pull _ V.point
  have hy : Spread V.nodes (fun i => V.Y.eval i) Y := h.second.pull _ V.point
  have hz : Spread V.nodes (fun i => V.Z.eval i) Z := h.third.pull _ V.point
  have h₁ := hx.leading hv.x V.first hs hi hj
  have h₂ := hy.leading hv.y V.second hs hi hj
  have h₃ := hz.leading hv.z V.third hs hi hj
  apply le_trans _ ((Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans (le_of_eq (by ring)))
  exact le_of_eq (by ring)

structure Prices (T : Triangle) (m l r : ℕ) : Prop where
  mpos : 0 < m
  lpos : 0 < l
  rpos : 0 < r
  md : m ∣ T.M
  ld : l ∣ T.L
  rd : r ∣ T.R
  middle : T.center.Price m
  left : T.left.Price l
  right : T.right.Price r

theorem Prices.rotate (h : T.Prices m l r) : T.rotate.Prices r m l :=
  ⟨h.rpos,h.mpos,h.lpos,h.rd,h.md,h.ld,h.right,Edge.Price.reverse h.middle,Edge.Price.reverse h.left⟩

theorem Prices.dvd (h : T.Prices m l r) {V : T.Curve E d} (hv : Moving V) :
    m*l*r ∣ V.X.leadingCoeff.natAbs*V.Y.leadingCoeff.natAbs*V.Z.leadingCoeff.natAbs := by
  have hm := h.middle hv.x hv.y V.center
  have hl := h.left hv.x hv.z V.left
  have hr := h.right hv.y hv.z V.right
  have hc := (T.ml.of_dvd_left h.md).of_dvd_right h.ld
  have hk := (T.mr.of_dvd_left h.md).of_dvd_right h.rd
  have hu := (T.lr.of_dvd_left h.ld).of_dvd_right h.rd
  apply (hk.mul_left hu).mul_dvd_of_dvd_of_dvd
  · apply hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hm _)
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left hl _
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right hr _

theorem Prices.cost (h : T.Prices m l r) (hv : X*Y*Z*G^4 ≤ m*l*r) :
    T.Cost X Y Z G :=
  ⟨m,h.mpos,h.md,h.middle,hv.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd T.hl h.ld)) (Nat.le_of_dvd T.hr h.rd))⟩

theorem Prices.budget (h : T.Prices m l r) (hv : X*Y*Z*G^4 ≤ m*l*r) :
    T.Budget X Y Z G := by
  refine ⟨h.cost hv,h.rotate.cost ?_,h.rotate.rotate.cost ?_⟩
  · convert! hv using 1 <;> ring
  convert! hv using 1 <;> ring

def Barrier (T : Triangle) (X Y Z G : ℕ) :=
  ∃ m l r, T.Prices m l r ∧ X*Y*Z*G^4 ≤ m*l*r

theorem Barrier.budget (h : T.Barrier X Y Z G) : T.Budget X Y Z G := by
  obtain ⟨_,_,_,hp,hv⟩ := h
  exact hp.budget hv

theorem Barrier.rotate (h : T.Barrier X Y Z G) : T.rotate.Barrier Y Z X G := by
  obtain ⟨m,l,r,hp,hv⟩ := h
  refine ⟨r,m,l,hp.rotate,?_⟩
  convert! hv using 1 <;> ring

theorem Barrier.excludes (h : T.Barrier X Y Z G) (hs : T.Sites E X Y Z)
    {V : T.Curve E d} (hv : Moving V) (hc : d < V.nodes.card)
    (hg : 3*(d+1) < G) : False := by
  obtain ⟨m,l,r,hp,hh⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.nodes.card by omega)
  have ht := hv.product hs.box hc hi hi
  rw [sub_self,Int.natAbs_zero,zero_add,one_pow,mul_one] at ht
  have he := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (lead_pos hv.x) (lead_pos hv.y))
    (lead_pos hv.z)) (hp.dvd hv)
  apply (hh.trans (he.trans ht)).not_gt
  rw [mul_comm _ (G^4),← mul_assoc,← mul_assoc]
  have h₀ : 0 < X := hs.x
  have h₁ : 0 < Y := hs.y
  have h₂ : 0 < Z := hs.z
  have hg' : 1 < G := by omega
  gcongr
  exact (Nat.pow_lt_pow_left hg (by decide : (3:ℕ) ≠ 0)).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))

end BoxMoments.Periods.Triangle
