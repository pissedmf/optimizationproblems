module

public import BoxMoments.CubeRatios.Scaling

/-!
# Every record gives one of the listed tags
-/

@[expose] public section

noncomputable section

namespace BoxMoments.CubeRatios

open Periods Periods.Triangle Patch Finset

variable {T : Triangle} {E : Points} {p r s G d X Y Z : ℕ}
    [NeZero p] {a b z : ZMod (p^2)}

theorem high (U : Record T E d p r s X Y Z) (h : T.Cubes p r s)
    (hg : 3*(d+1) ≤ G) (hv : X*Y*Z*G^4 ≤ p*r*s)
    (ht : Law a b z U.V.X.leadingCoeff U.V.Y.leadingCoeff)
    (hl : T.left.Raised s U.V.X U.V.Z) (hr : T.right.Raised r U.V.Y U.V.Z) :
    z ∈ tags G d X Y Z a b (read s T.left) (read r T.right) := by
  have he := h.coprime.2.2
  obtain ⟨w,hw⟩ := Int.natCast_dvd.mpr (he.mul_dvd_of_dvd_of_dvd hl.divides hr.divides)
  have hu := window (i := 1) (j := 1) (x := U.V.X.leadingCoeff) (y := U.V.Y.leadingCoeff)
    U h hg hv (by simp [mul_comm s r]) (by simp) (by simp) hw
  rw [Nat.div_one,Nat.div_one] at hu
  have hs := hu.units h.left.prime h.ps
  have hr' := hu.units h.right.prime h.pr
  have h₁ := factor_eq (k := r) (x := w) h.L h.left hl
    ((ZMod.isUnit_iff_coprime _ _).mpr he.symm) (by rw [hw,Nat.cast_mul,mul_assoc])
  have h₂ := factor_eq (k := s) (x := w) h.R h.right hr
    ((ZMod.isUnit_iff_coprime _ _).mpr he) (by rw [hw,mul_comm s r,Nat.cast_mul,mul_assoc])
  have ha := allowed_mem h.left.prime hu.zlim hu.xlim hs.2.2 hs.1 h₁
    (by rw [mul_comm (_ / _)]; exact hu.xz.trans h.ps)
  have hb := allowed_mem h.right.prime hu.zlim hu.ylim hr'.2.2 hr'.2.1 h₂
    (by rw [mul_comm (_ / _)]; exact hu.yz.trans h.pr)
  refine mem_union.mpr (Or.inl (in_pool ha hb ?_ ht))
  have hx := Int.natAbs_pos.mp hu.posX
  have hy := Int.natAbs_pos.mp hu.posY
  have hz := Int.natAbs_pos.mp hu.posZ
  simp only [key,ratio,pow_one]
  field_simp

theorem low (U : Record T E d p r s X Y Z) (h : T.Cubes p r s)
    (hg : 3*(d+1) ≤ G) (hv : X*Y*Z*G^4 ≤ p*r*s)
    (ht : Law a b z U.V.X.leadingCoeff U.V.Y.leadingCoeff)
    (hl : T.left.swap.Raised s U.V.Z U.V.X) (hr : T.right.swap.Raised r U.V.Z U.V.Y) :
    z ∈ tags G d X Y Z a b (read s T.left) (read r T.right) := by
  obtain ⟨x,hx⟩ := Int.natCast_dvd.mpr hl.divides
  obtain ⟨y,hy⟩ := Int.natCast_dvd.mpr hr.divides
  have hu := window (k := 1) (z := U.V.Z.leadingCoeff) U h hg hv (by simp [mul_comm s r])
    hx hy (by simp)
  rw [Nat.div_one] at hu
  have hs := hu.units h.left.prime h.ps
  have hr' := hu.units h.right.prime h.pr
  have h₁ := factor_eq (k := 1) (x := x) h.L h.left.reverse hl
    (by simp) (by simpa using hx)
  have h₂ := factor_eq (k := 1) (x := y) h.R h.right.reverse hr
    (by simp) (by simpa using hy)
  have ha := allowed_mem h.left.prime hu.xlim hu.zlim hs.1 hs.2.2 h₁ (hu.xz.trans h.ps)
  have hb := allowed_mem h.right.prime hu.ylim hu.zlim hr'.2.1 hr'.2.2 h₂ (hu.yz.trans h.pr)
  refine mem_union.mpr (Or.inr (in_pool ha hb ?_ ht))
  have hx' := Int.natAbs_pos.mp hu.posX
  have hy' := Int.natAbs_pos.mp hu.posY
  have hz := Int.natAbs_pos.mp hu.posZ
  have hp := h.left.prime.pos
  simp only [key,hx,hy,Int.cast_mul,Int.cast_natCast,ratio,pow_one]
  field_simp

theorem listed (U : Record T E d p r s X Y Z) (h : T.Cubes p r s)
    (hg : 3*(d+1) ≤ G) (hv : X*Y*Z*G^4 ≤ p*r*s)
    (ht : Law a b z U.V.X.leadingCoeff U.V.Y.leadingCoeff) :
    z ∈ tags G d X Y Z a b (read s T.left) (read r T.right) :=
  (U.shapes h).elim (fun he => high U h hg hv ht he.1 he.2)
    (fun he => low U h hg hv ht he.1 he.2)

end BoxMoments.CubeRatios
