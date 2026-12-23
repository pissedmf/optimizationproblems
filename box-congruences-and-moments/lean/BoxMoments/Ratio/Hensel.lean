module

public import BoxMoments.Local.Conclusion

/-!
# Separating integral roots by a Bézout identity

Suppose an integer Δ belongs to the ideal of P and its derivative.
At a prime p two roots that agree through vₚ(Δ)+1 digits agree up to
the precision of the polynomial congruence less vₚ(Δ) digits.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local

namespace Ratio

def Bezout (P : ℤ[X]) (Δ : ℕ) : Prop :=
  ∃ U V : ℤ[X], P * U + derivative P * V = C (Δ : ℤ)

def Root (P : ℤ[X]) (p j : ℕ) (x : ℤ) := (p : ℤ)^j ∣ P.eval x

variable {p j k i Δ : ℕ} {x y a b : ℤ} {P : ℤ[X]}

theorem exact_cancel (hp : p.Prime) (ha : Exact p i a) (h : (p : ℤ)^(i+j) ∣ a*b) :
    (p : ℤ)^j ∣ b := by
  rw [pow_add,← ha.restore,mul_assoc,Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))] at h
  have hd := cancel_at (b := 0) hp ha.unit (by rw [sub_zero]; exact h)
  rwa [sub_zero] at hd

theorem Root.down (h : Root P p j x) (hi : i ≤ j) : Root P p i x :=
  (pow_dvd_pow _ hi).trans h

theorem root_iff (P : ℤ[X]) (p j : ℕ) (x : ℤ) :
    Root P p j x ↔ (P.map (Int.castRingHom (ZMod (p^j)))).eval (x : ZMod (p^j)) = 0 := by
  rw [Root,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (eval_map_apply (Int.castRingHom (ZMod (p^j))) x (p := P)).symm.congr_left

theorem taylor_root (hx : Root P p k x) (hy : Root P p k y)
    (hd : (p : ℤ)^j ∣ y-x) (hk : k ≤ j+j) :
    (p : ℤ)^k ∣ (derivative P).eval x * (y-x) := by
  let R := ZMod (p^k)
  let f := Int.castRingHom R
  have hs : (f (y-x))^2 = 0 := by
    rw [← map_pow]
    change (((y-x)^2 : ℤ) : ZMod (p^k)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow,sq]
    exact (pow_dvd_pow _ hk).trans (by rw [pow_add]; exact mul_dvd_mul hd hd)
  have ht := eval_add_of_sq_eq_zero (P.map f) (f x) (f (y-x)) hs
  rw [← map_add,add_sub_cancel,eval_map_apply,eval_map_apply,derivative_map,
    eval_map_apply,← map_mul] at ht
  rw [Root,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  change f _ = 0 at hx hy
  rw [hy,hx,zero_add] at ht
  rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ht.symm

theorem lift_one (hp : p.Prime) (hb : Bezout P Δ) (hΔ : 0 < Δ)
    (hx : Root P p (ord p Δ+(j+1)) x) (hy : Root P p (ord p Δ+(j+1)) y)
    (h : (p : ℤ)^j ∣ y-x) (hj : ord p Δ < j) : (p : ℤ)^(j+1) ∣ y-x := by
  have he := taylor_root hx hy h (by omega)
  obtain ⟨U,V,hu⟩ := hb
  have hv := congrArg (eval x) hu
  rw [eval_add,eval_mul,eval_mul,eval_C] at hv
  apply exact_cancel hp (exact_ord hp hΔ)
  rw [← hv,add_mul,mul_right_comm ((derivative P).eval x)]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _) (dvd_mul_of_dvd_left he _)

theorem root_unique (hp : p.Prime) (hb : Bezout P Δ) (hΔ : 0 < Δ)
    (hx : Root P p k x) (hy : Root P p k y)
    (h : (p : ℤ)^(ord p Δ+1) ∣ y-x) (hj : ord p Δ+j ≤ k) : (p : ℤ)^j ∣ y-x := by
  rcases le_total j (ord p Δ+1) with hl | hl
  · exact (pow_dvd_pow _ hl).trans h
  induction j,hl using Nat.le_induction with
  | base => exact h
  | succ j ht ih =>
    exact lift_one hp hb hΔ (hx.down hj) (hy.down hj) (ih (by omega)) ht

end Ratio

end BoxMoments.Pairing.Local
