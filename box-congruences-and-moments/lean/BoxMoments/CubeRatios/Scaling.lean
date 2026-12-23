module

public import BoxMoments.CubeRatios.Pool

/-!
# Removing the two compulsory factors
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.CubeRatios

open Periods Periods.Triangle

variable {m p r s G d X Y Z : ℕ} {x y z : ℤ}

def read {m : ℕ} (p : ℕ) (e : Edge m) : Outer p :=
  ⟨e.A,e.B,(e.C/(p:ℤ) : ℤ)⟩

theorem read_swap (p : ℕ) (e : Edge m) : read p e.swap = (read p e).swap := rfl

theorem factor_eq {e : Edge m} {P Q : ℤ[X]} (hm : m = p^2) (h : e.Mixed p p)
    (ht : e.Raised p P Q) {k : ℕ} (hk : IsUnit (k:ZMod p))
    (he : Q.leadingCoeff = (p:ℤ)*((k:ℤ)*x)) :
    (x:ZMod p) = (read p e).factor k*(P.leadingCoeff:ZMod p)^2 := by
  have hd : p ∣ m := hm ▸ dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)
  have hu := ((e.regular _ h.prime hd).2.1.pow 2).mul hk
  have hc := (Int.mul_ediv_cancel' (show (p:ℤ) ∣ e.C from by
    obtain ⟨c,he',_⟩ := h.factor
    exact ⟨c,he'⟩)).symm
  have hh := ht.equation hc he
  rw [Int.cast_mul,Int.cast_natCast,← mul_assoc] at hh
  simp only [read,Outer.factor]
  rw [mul_assoc _ ((↑(e.C/(p:ℤ)):ZMod p)*e.A),← hh,← mul_assoc,
    ZMod.inv_mul_of_unit _ hu,one_mul]

structure Window (p G X Y Z : ℕ) (x y z : ℤ) : Prop where
  posX : 0 < x.natAbs
  posY : 0 < y.natAbs
  posZ : 0 < z.natAbs
  xlim : x.natAbs ≤ X
  ylim : y.natAbs ≤ Y
  zlim : z.natAbs ≤ Z
  gap : 1 < G
  volume : X*Y*Z*G ≤ p

theorem Window.xz (h : Window p G X Y Z x y z) : X*Z*G ≤ p := by
  have he := h.posY.trans_le h.ylim
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right X he))).trans
    h.volume

theorem Window.yz (h : Window p G X Y Z x y z) : Y*Z*G ≤ p := by
  have he := h.posX.trans_le h.xlim
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left Y he))).trans
    h.volume

theorem below {q : ℕ} (hq : q.Prime) (hx : 0 < x.natAbs)
    (hu : x.natAbs ≤ X) (hg : 1 < G) (hv : X*G ≤ q) : IsUnit (x:ZMod q) := by
  rw [Pairing.unit_iff,Nat.coprime_comm,hq.coprime_iff_not_dvd]
  exact fun h => (lt_mul_of_one_lt_right (hx.trans_le hu) hg).not_ge
    (hv.trans ((Nat.le_of_dvd hx h).trans hu))

theorem Window.units (h : Window p G X Y Z x y z) {q : ℕ} (hq : q.Prime) (hl : p ≤ q) :
    IsUnit (x:ZMod q) ∧ IsUnit (y:ZMod q) ∧ IsUnit (z:ZMod q) :=
  ⟨below hq h.posX h.xlim h.gap ((Nat.mul_le_mul_right G
      (Nat.le_mul_of_pos_right X (h.posZ.trans_le h.zlim))).trans (h.xz.trans hl)),
    below hq h.posY h.ylim h.gap ((Nat.mul_le_mul_right G
      (Nat.le_mul_of_pos_right Y (h.posZ.trans_le h.zlim))).trans (h.yz.trans hl)),
    below hq h.posZ h.zlim h.gap ((Nat.mul_le_mul_right G
      (Nat.le_mul_of_pos_left Z (h.posX.trans_le h.xlim))).trans (h.xz.trans hl))⟩

theorem window {T : Triangle} {E : Points} (U : Record T E d p r s X Y Z)
    (h : T.Cubes p r s) (hg : 3*(d+1) ≤ G) (hv : X*Y*Z*G^4 ≤ p*r*s)
    {i j k : ℕ} (hi : i*j*k = r*s)
    (hx : U.V.X.leadingCoeff = (i:ℤ)*x)
    (hy : U.V.Y.leadingCoeff = (j:ℤ)*y)
    (hz : U.V.Z.leadingCoeff = (k:ℤ)*z) :
    Window p G (3*(d+1)*X/i) (3*(d+1)*Y/j) (3*(d+1)*Z/k) x y z := by
  have hr := h.right.prime.pos
  have hs := h.left.prime.pos
  have he : 0 < i*j*k := hi.symm ▸ Nat.mul_pos hr hs
  have positive {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b :=
    ⟨Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) h,Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) h⟩
  obtain ⟨hij,hk⟩ := positive (show 0 < i*j*k from he)
  obtain ⟨hi',hj⟩ := positive hij
  have ha := lead_pos U.moves.x
  have hb := lead_pos U.moves.y
  have hc := lead_pos U.moves.z
  have hx' := U.boundX
  have hy' := U.boundY
  have hz' := U.boundZ
  rw [hx,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at ha hx'
  rw [hy,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hb hy'
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hc hz'
  refine ⟨(positive ha).1,(positive hb).1,(positive hc).1,
    (Nat.le_div_iff_mul_le hi').mpr hx',(Nat.le_div_iff_mul_le hj).mpr hy',
    (Nat.le_div_iff_mul_le hk).mpr hz',by omega,?_⟩
  let D := 3*(d+1)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < i*j*k from he)
  calc
    _ = (D*X/i*i)*(D*Y/j*j)*(D*Z/k*k)*G := by unfold D; ring
    _ ≤ D*X*(D*Y)*(D*Z)*G := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
        (Nat.div_mul_le_self _ _))
    _ ≤ G*X*(G*Y)*(G*Z)*G := by unfold D; gcongr
    _ = X*Y*Z*G^4 := by ring
    _ ≤ p*r*s := hv
    _ = _ := by rw [hi,mul_assoc]

end BoxMoments.CubeRatios
