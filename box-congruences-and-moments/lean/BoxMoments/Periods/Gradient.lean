module

public import BoxMoments.Periods.Degrees

/-!
# Local regularity of the lift

At the central prime there are two cases. Before the entire
mixed factor is cut off, the reduced linear coefficient is a unit.
After that cut the modulus has just one central prime left.
The derivative itself is a smooth equation on its zero set.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Periods

open Polynomial Patch

variable {m p : ℕ} {P Q : ℤ[X]}

theorem Slice.linear_regular (W : Slice) (a : ℤ) (U : ℤ[X]) (hp : p.Prime)
    (hq : (W.quadratic:ZMod p) = 0)
    (hl : ∀ f : ℤ[X] →+* ZMod p, IsUnit (f W.linear)) (z : ℤ × ℤ) :
    RegularAt p (W.form a U) z := by
  let : Fact p.Prime := ⟨hp⟩
  let f := eval₂RingHom (Int.castRingHom (ZMod p)) (z.1:ZMod p)
  have he : f X = (z.1:ZMod p) := eval₂_X _ _
  apply W.regular
  rw [satisfies,← he,W.grad_apply,hq,mul_zero,zero_mul,add_zero]
  exact (hl f).ne_zero

theorem Edge.slope_unit (e : Edge m) (hm : 0 < m) (a : ℤ) (hp : p.Prime)
    (hd : p ∣ rest m a) (f : ℤ[X] →+* ZMod p) : IsUnit (f (e.slope a Q)) := by
  obtain ⟨hu,_,he⟩ := e.regular p hp (hd.trans (rest_dvd _ _))
  simp only [slope,map_mul,map_add,map_intCast,he,zero_mul,add_zero]
  exact (residual_unit hm a hp hd).mul hu

namespace Frame.System.Chart

variable {S : Frame} {J : System S} {D : Axes} (H : Chart J D P Q)

theorem side_left (hp : p.Prime) (hd : p ∣ rest S.L D.a) (z : ℤ × ℤ) :
    RegularAt p (H.leftSlice.form D.a (base D P)) z :=
  H.leftSlice.linear_regular _ _ hp (Int.cast_zero) (J.left.slope_unit S.hl D.a hp hd) z

theorem side_right (hp : p.Prime) (hd : p ∣ rest S.R D.b) (z : ℤ × ℤ) :
    RegularAt p (H.rightSlice.form D.a (base D P)) z :=
  H.rightSlice.linear_regular _ _ hp (Int.cast_zero) (J.right.slope_unit S.hr D.b hp hd) z

theorem early (h : S.F ∣ rest S.T (S.middle D.a D.b)) (z : ℤ × ℤ) :
    RegularAt S.F (H.centerSlice.form D.a (base D P)) z := by
  have he := (CharP.cast_eq_zero_iff (ZMod S.F) S.F _).mpr h
  apply H.centerSlice.linear_regular _ _ J.prime
  · simp only [centerSlice,bend,Int.cast_mul,Int.cast_natCast,he,zero_mul]
  intro f
  simp only [centerSlice,slope,map_mul,map_add,map_intCast,map_natCast,he,zero_mul,add_zero]
  exact residual_unit S.ht _ J.prime h

theorem late (J : System S) (h : ¬S.F ∣ rest S.T (S.middle D.a D.b)) :
    S.main D.a D.b = S.F ∧ ¬S.F ∣ D.a.natAbs ∧
      (2:ZMod S.F)*(J.bend D:ZMod S.F) ≠ 0 := by
  let : Fact S.F.Prime := ⟨J.prime⟩
  have hr := ((J.prime.coprime_iff_not_dvd.mpr h).symm.pow_right 2).eq_one_of_dvd
    ((rest_dvd _ _).trans J.upper)
  have hc : mid S D = S.T := by
    simpa only [mid,hr,mul_one] using cut_rest S.T (S.middle D.a D.b)
  have hd := annihilates D (hc.symm ▸ J.lower : S.F ∣ mid S D)
  obtain ⟨ha,hb⟩ := D.axis (to_prime S.first J.lower) (to_prime S.second J.lower) hd
  refine ⟨by rw [main,hr,one_mul],?_,?_⟩
  · rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ha.ne_zero
  have ht : (2:ZMod S.F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (mt (CharP.cast_eq_zero_iff (ZMod S.F) S.F 2).mp
        (mt (Nat.prime_dvd_prime_iff_eq J.prime Nat.prime_two).mp J.odd))
  rw [bend,hr,Nat.cast_one,one_mul,Int.cast_mul]
  exact mul_ne_zero ht (mul_ne_zero J.unit.ne_zero hb.ne_zero)

end Frame.System.Chart

end BoxMoments.Periods
