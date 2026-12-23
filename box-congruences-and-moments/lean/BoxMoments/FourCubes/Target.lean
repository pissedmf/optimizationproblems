module

public import BoxMoments.FourCubes.Data

/-!
# Exact deficit at the prime assigned to each reading
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.FourCubes

open Triples Adelic RationalData

def site : Point := fun _ => 1

def pair : Copies := (site,site)

namespace Pattern

variable (P : Pattern)

theorem signed_component (r : Reading) (i : Index) :
    (ZMod.prodEquivPi P.M P.coprime) (signed (sign r) P.coeff i) r = P.raw r i := by
  unfold signed
  split
  · rename_i h
    rw [map_neg,Pi.neg_apply,P.component,localValue,signed,ite_eq_left h,neg_neg]
  rename_i h
  rw [P.component,localValue,signed,ite_eq_right h]

theorem target (r : Reading) :
    ((Triples.read P.coeff pair r).val:ZMod (P.M r)) = (P.p r:ZMod (P.M r)) := by
  let f := ZMod.prodEquivPi P.M P.coprime
  have he (a : ZMod P.Q) : (a.val:ZMod (P.M r)) = f a r := by
    rw [show f a r = _ from ZMod.prodEquivPi_apply _ _ a r,← Pairing.red_eq]
    rfl
  have hx : (Triples.exchange r pair).1 = site := by
    funext i
    simp [Triples.exchange,pair]
  have ho : (1:ZMod P.Q)⁻¹ = 1 := by
    simpa only [one_mul] using ZMod.mul_inv_of_unit (1:ZMod P.Q) isUnit_one
  rw [he,Triples.read,hx,part,Fin.sum_univ_three]
  unfold f
  simp only [site,reciprocal,Int.cast_one,ho,mul_one,map_add,Pi.add_apply,P.signed_component]
  simp [raw,show (0:Index) ≠ 2 by decide,show (1:Index) ≠ 2 by decide]
  ring

theorem deficit_one (r : Reading) :
    deficit (levels P.coeff (P.p r)) (columns P.coeff pair (P.p r) r) = 1 := by
  have h := P.target r
  let z := Triples.read P.coeff pair r
  have eq (i : ℕ) (hi : i ≤ 3) : P.p r^i ∣ z.val ↔ P.p r^i ∣ P.p r := by
    have hd : P.p r^i ∣ P.M r := pow_dvd_pow _ hi
    have he := congrArg (ZMod.castHom hd (ZMod (P.p r^i))) h
    rw [map_natCast,map_natCast] at he
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
    exact iff_of_eq (congrArg (· = 0) he)
  have hn : ¬ P.p r^2 ∣ z.val := (eq 2 (by decide)).not.mpr fun hd =>
    (show P.p r < P.p r^2 by have := P.big r; nlinarith).not_ge
      (Nat.le_of_dvd (P.prime r).pos hd)
  have h₁ := (eq 1 (by decide)).mpr (by simp)
  have h₂ := Nat.dvd_gcd (show P.p r^1 ∣ P.Q from
    (pow_dvd_pow (P.p r) (show 1 ≤ 3 by decide)).trans
      (dvd_prod_of_mem P.M (mem_univ r))) h₁
  have h₃ := ((P.prime r).pow_dvd_iff_le_factorization (Pairing.depth_pos z).ne').mp
    (show P.p r^1 ∣ Pairing.depth z from h₂)
  have ht := Conflicts.depth_order (P.p r) z
  rw [P.factor] at ht
  have hu : 3 - exponent (P.p r) z < 2 := by
    by_contra! he
    exact hn (Conflicts.divides (P.prime r) (P.factor r) he)
  have hc : columns P.coeff pair (P.p r) r = 2 :=
    show exponent (P.p r) z = 2 by omega
  have hl : levels P.coeff (P.p r) = fun _ => 3 := by
    funext i
    unfold levels exponent
    rw [P.order,P.factor]
  rw [hc,hl]
  decide

end Pattern

end BoxMoments.FourCubes
