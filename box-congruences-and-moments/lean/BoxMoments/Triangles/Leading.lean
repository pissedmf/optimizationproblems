module

public import BoxMoments.Triangles.Network

/-!
# Leading divisibility for a moving pair

The coefficient at the sum of the degrees gives the general
divisibility. If the equation is linear modulo a prime square,
one compulsory digit in the product forces two.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Periods.Edge

variable {m n k p : ℕ} {e : Edge m} {P Q : ℤ[X]}

def Price (e : Edge m) (k : ℕ) :=
  ∀ ⦃P Q : ℤ[X]⦄, 0 < P.natDegree → 0 < Q.natDegree → e.Solves P Q →
    k ∣ P.leadingCoeff.natAbs * Q.leadingCoeff.natAbs

theorem Price.reverse (h : e.Price k) : e.swap.Price k := by
  intro P Q hp hq hs
  rw [mul_comm]
  exact h hq hp ((e.swap_iff Q P).mp hs)

theorem Price.weaken (h : e.Price k) (hd : n ∣ k) : e.Price n :=
  fun _ _ hp hq hs => hd.trans (h hp hq hs)

theorem one_price (e : Edge m) : e.Price 1 := fun _ _ _ _ _ => one_dvd _

theorem coeff (h : e.Solves P Q) (i : ℕ) :
    (m:ℤ) ∣ e.A * P.coeff i + e.B * Q.coeff i + e.C * (P*Q).coeff i := by
  have he : value e P Q =
      Polynomial.C e.A * P + Polynomial.C e.B * Q + Polynomial.C e.C * (P*Q) := by
    simp [value,mul_assoc]
  rw [Solves,he,← C_eq_natCast (R := ℤ),C_dvd_iff_dvd_coeff] at h
  simpa only [coeff_add,coeff_C_mul] using h i

theorem linear_digit (h : e.Solves P Q) (hm : n ∣ m) (hc : (n:ℤ) ∣ e.C) (i : ℕ) :
    (n:ℤ) ∣ e.A * P.coeff i + e.B * Q.coeff i :=
  (dvd_add_left (dvd_mul_of_dvd_left hc _)).mp ((Int.ofNat_dvd.mpr hm).trans (coeff h i))

theorem top (h : e.Solves P Q) (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) :
    (m:ℤ) ∣ e.C * (P.leadingCoeff * Q.leadingCoeff) := by
  have he := coeff h (P.natDegree + Q.natDegree)
  rw [coeff_mul_degree_add_degree,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + Q.natDegree by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < P.natDegree + Q.natDegree by omega),
    mul_zero,mul_zero,add_zero,zero_add] at he
  exact he

theorem general (e : Edge m) (hm : 0 < m) : e.Price (rest m e.C) := by
  intro P Q hp hq hs
  apply (rest_iff hm).mpr
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp (top hs hp hq)

theorem exact_mixed {b : ℤ} (he : m = n*k) (hn : 0 < n)
    (hc : e.C = (n:ℤ)*b) (hu : IsUnit (b:ZMod k)) : e.Price k := by
  intro P Q hp hq hs
  have hd := top hs hp hq
  rw [hc,mul_assoc,he,Nat.cast_mul,mul_dvd_mul_iff_left (by positivity : (n:ℤ) ≠ 0)] at hd
  rw [← Int.natAbs_mul,← Int.natCast_dvd]
  exact Secants.cancel hu hd

theorem higher (hs : e.Solves P Q) (h : Q.natDegree < P.natDegree)
    (hm : n ∣ m) (hc : (n:ℤ) ∣ e.C) : n ∣ P.leadingCoeff.natAbs := by
  have hd := linear_digit hs hm hc P.natDegree
  rw [coeff_eq_zero_of_natDegree_lt h,mul_zero,add_zero] at hd
  exact Int.natCast_dvd.mp (Secants.cancel
    (all_units fun p hp h₀ => (e.regular p hp (h₀.trans hm)).1) hd)

theorem share (hs : e.Solves P Q) (h : P.natDegree = Q.natDegree)
    (hm : n ∣ m) (hc : (n:ℤ) ∣ e.C) (hd : n ∣ P.leadingCoeff.natAbs) :
    n ∣ Q.leadingCoeff.natAbs := by
  have hh := linear_digit hs hm hc P.natDegree
  rw [← leadingCoeff,h,← leadingCoeff] at hh
  have he := (dvd_add_right (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hd) _)).mp hh
  exact Int.natCast_dvd.mp (Secants.cancel
    (all_units fun p hp h₀ => (e.regular p hp (h₀.trans hm)).2.1) he)

theorem improved (hp : p.Prime) (hm : p^2 ∣ m) (hc : (↑(p^2):ℤ) ∣ e.C)
    (h : e.Price p) : e.Price (p^2) := by
  intro P Q hP hQ hs
  have ht := (e.swap_iff _ _).mpr hs
  rcases lt_trichotomy P.natDegree Q.natDegree with hlt | he | hlt
  · exact dvd_mul_of_dvd_right (higher ht hlt hm hc) _
  · have hd : p ∣ p^2 := dvd_pow_self _ (by decide)
    have hv := hd.trans hm
    have hu := (Int.ofNat_dvd.mpr hd).trans hc
    rcases hp.dvd_mul.mp (h hP hQ hs) with ha | hb
    · rw [sq]
      exact Nat.mul_dvd_mul ha (share hs he hv hu ha)
    rw [sq]
    exact Nat.mul_dvd_mul (share ht he.symm hv hu hb) hb
  exact dvd_mul_of_dvd_left (higher hs hlt hm hc) _

end BoxMoments.Periods.Edge
