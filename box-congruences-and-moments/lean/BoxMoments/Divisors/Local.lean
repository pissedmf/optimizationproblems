module

public import BoxMoments.Divisors.Bracket

/-!
# A local algebraic replacement for the divisor calculation

The relation between leading coefficients is written in the direction
in which the ratio is integral. The other direction exchanges the factors.
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing

namespace BoxMoments.Divisors

attribute [local instance 2000] Ring.toIntAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {m n b c d : ℕ} {x u v : R}
  {F G : R[X]}

structure Data (m n b c : ℕ) (F G : R[X]) (x u v : R) : Prop where
  left : F.natDegree ≤ m
  right : G.natDegree ≤ n
  changes : Levels u F
  product : Levels v (F*G)
  relation : F.coeff m ^ b = x * G.coeff n ^ c

theorem Data.map (h : Data m n b c F G x u v) (f : R →+* S) :
    Data m n b c (F.map f) (G.map f) (f x) (f u) (f v) where
  left := natDegree_map_le.trans h.left
  right := natDegree_map_le.trans h.right
  changes := h.changes.map f
  product := by rw [← Polynomial.map_mul]; exact h.product.map f
  relation := by
    rw [coeff_map,coeff_map,← _root_.map_pow,h.relation,_root_.map_mul,_root_.map_pow]

theorem power_rule (D : Derivation ℤ R R) (y : R) (k : ℕ) :
    D (y^k) * y = k * y^k * D y := by
  cases k with
  | zero => simp
  | succ k =>
    rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
    ring

theorem ratio_rule {f g : R} (D : Derivation ℤ R R) (hb : d*b = n) (hc : d*c = m)
    (hr : f^b = x*g^c) :
    d * (f*g) * g^c * D x = g^c * x * (n*g*D f - m*f*D g) := by
  have hh := congrArg D hr
  rw [D.leibniz,smul_eq_mul,smul_eq_mul] at hh
  have hf := power_rule D f b
  rw [hr,← congrArg D hr] at hf
  rw [← hb,← hc,Nat.cast_mul,Nat.cast_mul]
  linear_combination -(d: R)*f*g*hh + (d:R)*g*hf - (d:R)*x*f*power_rule D g c

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R}

theorem Data.tiny (h : Data m n b c F G x u v) (hπ : Irreducible π)
    (hb : d*b = n) (hc : d*c = m) :
    Tiny π x (d * (F.coeff m * G.coeff n) * G.coeff n ^ c) (u*v * G.coeff n ^ c) := by
  intro N _ D hd
  have r := h.map (cut π N)
  have hm := bracket_top D r.left r.right r.changes r.product
    (deriv_divisible hπ hd u) (deriv_divisible hπ hd v)
  simp only [_root_.map_mul,_root_.map_pow,_root_.map_natCast,← coeff_map]
  rw [ratio_rule D hb hc r.relation, mul_assoc _ (_^c) (cut π N x),mul_comm (_^c*cut π N x)]
  exact mul_dvd_mul hm (dvd_refl _)

variable [Algebra ℚ R]

def Kills {S : Type*} [CommRing S] (P : ℤ[X]) (x : S) :=
  (P.map (Int.castRingHom S)).eval x = 0

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem nat_unit (hd : 0 < d) : IsUnit (d : R) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne' : (d:ℚ) ≠ 0)).map
    (algebraMap ℚ R)

theorem Data.local_result (h : Data m n b c F G x u v)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m)
    (hx : x ≠ 0) (ht : u*v ≠ 0) (hs : ¬u*v ∣ F.coeff m * G.coeff n) :
    IsUnit x ∧ IsAlgebraic ℚ (residue R x) ∧ ∀ P : ℤ[X], Kills P (residue R x) →
      u*v ∣ F.coeff m * G.coeff n * (P.map (Int.castRingHom R)).eval x := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let a := F.coeff m * G.coeff n
  have ha : a ≠ 0 := fun he => hs (by change u*v ∣ a; rw [he]; exact dvd_zero _)
  have hg := pow_ne_zero c (right_ne_zero_of_mul ha)
  have hd' : IsUnit (d : R) := nat_unit hd
  have hn := mul_ne_zero (mul_ne_zero hd'.ne_zero ha) hg
  have hnt := mul_ne_zero ht hg
  have hno : ¬u*v*G.coeff n^c ∣ d*a*G.coeff n^c := by
    rw [mul_dvd_mul_iff_right hg,hd'.dvd_mul_left]
    exact hs
  have hr := h.tiny hπ hb hc
  refine ⟨hr.unit hπ hn hnt hno hx,hr.algebraic hπ hn hnt hno,?_⟩
  intro P hp
  have hv := hr.vanish hπ hn hnt P hp
  rw [mul_right_comm ((d:R)*_),mul_dvd_mul_iff_right hg,mul_assoc (d:R),
    hd'.dvd_mul_left] at hv
  exact hv

end BoxMoments.Divisors
