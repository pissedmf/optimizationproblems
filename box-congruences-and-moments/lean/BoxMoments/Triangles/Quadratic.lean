module

public import BoxMoments.Triangles.Refined

/-!
# The quadratic coefficient at an outer cube

Multiply by the conjugate of the linear coefficient of the
second input. The sole error term has two factors of the prime.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Periods.Edge

variable {m p : ℕ} {P Q : ℤ[X]} {e : Edge m} {c : ℤ}

theorem conjugate (hs : e.Solves P Q) (hm : m = p^2) (he : e.C = (p:ℤ)*c) :
    (m:ℤ[X]) ∣ ((e.A*e.B:ℤ):ℤ[X])*P + ((e.B^2:ℤ):ℤ[X])*Q -
      (((p:ℤ)*c*e.A:ℤ):ℤ[X])*(P*P) := by
  have h₁ := dvd_mul_of_dvd_right hs ((e.B:ℤ[X])-(p:ℤ[X])*c*P)
  have h₂ := dvd_mul_right (m:ℤ[X]) ((c:ℤ[X])^2*P^2*Q)
  convert! dvd_add h₁ h₂ using 1
  simp only [value,he,hm,Int.cast_pow,Int.cast_mul,Nat.cast_pow,Int.cast_natCast]
  ring

theorem outer_coeff (hs : e.Solves P Q) (hm : m = p^2) (he : e.C = (p:ℤ)*c)
    {i : ℕ} (hi : P.natDegree < i) :
    (↑(p^2):ℤ) ∣ e.B^2 * Q.coeff i - (p:ℤ)*c*e.A*(P*P).coeff i := by
  have h := conjugate hs hm he
  have hc (a : ℤ) : (a:ℤ[X]) = Polynomial.C a := by simp
  rw [← C_eq_natCast (R := ℤ),C_dvd_iff_dvd_coeff] at h
  simpa only [hm,hc,coeff_sub,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hi,
    mul_zero,zero_add] using h i

theorem unitB (e : Edge m) : IsUnit (e.B:ZMod m) :=
  all_units (fun p hp hd => (e.regular p hp hd).2.1)

theorem low_forces (hs : e.Solves P Q) (hm : m = p^2)
    (he : e.C = (p:ℤ)*c) (h₀ : 0 < P.natDegree)
    (hu : IsUnit (c:ZMod p)) (hp : p.Prime)
    (ha : ¬p ∣ P.leadingCoeff.natAbs) : P.natDegree+P.natDegree ≤ Q.natDegree := by
  by_contra! ht
  have hd : p ∣ m := hm ▸ dvd_pow_self p (by decide : (2:ℕ) ≠ 0)
  have hv := (e.regular p hp hd).1
  have hi := outer_coeff hs hm he (show P.natDegree < P.natDegree+P.natDegree by omega)
  rw [coeff_eq_zero_of_natDegree_lt ht,coeff_mul_degree_add_degree,mul_zero,zero_sub,dvd_neg,
    Nat.cast_pow,sq,mul_assoc (p:ℤ) c,mul_assoc (p:ℤ) (c*e.A),
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)] at hi
  have hc : IsUnit ((c*e.A:ℤ):ZMod p) := by rw [Int.cast_mul]; exact hu.mul hv
  have hh := Int.natCast_dvd.mp (Secants.cancel hc hi)
  rw [Int.natAbs_mul] at hh
  exact (hp.dvd_mul.mp hh).elim ha ha

theorem high_forces (hs : e.Solves P Q) (hm : m = p^2)
    (he : e.C = (p:ℤ)*c) (ha : ¬p^2 ∣ Q.leadingCoeff.natAbs) :
    Q.natDegree ≤ P.natDegree+P.natDegree := by
  by_contra! ht
  have hi := outer_coeff hs hm he (show P.natDegree < Q.natDegree by omega)
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ht),mul_zero,sub_zero] at hi
  have hv := e.unitB.pow 2
  rw [← Int.cast_pow] at hv
  rw [← hm] at hi ha
  exact ha (Int.natCast_dvd.mp (Secants.cancel hv hi))

theorem relation (hs : e.Solves P Q) (hm : m = p^2) (hp : p.Prime)
    (he : e.C = (p:ℤ)*c) (h₀ : 0 < P.natDegree)
    (hd : Q.natDegree = P.natDegree+P.natDegree) {v : ℤ}
    (hv : Q.leadingCoeff = (p:ℤ)*v) :
    (e.B:ZMod p)^2*v = (c:ZMod p)*e.A*(P.leadingCoeff:ZMod p)^2 := by
  have hi := outer_coeff hs hm he (show P.natDegree < Q.natDegree by omega)
  rw [← leadingCoeff,hv,hd,coeff_mul_degree_add_degree, Nat.cast_pow,sq] at hi
  have hh : (p:ℤ) ∣ e.B^2*v-c*e.A*P.leadingCoeff^2 := by
    apply (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp
    convert! hi using 1
    ring
  have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,sub_eq_zero] using he'

end BoxMoments.Periods.Edge
