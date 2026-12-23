module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A place surviving the determinant

Cancel the integer gcd of the determinant and the modulus by Bézout.
Any prime of the remaining modulus can be used, even if it divides
the determinant. The same place works for every equation.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace BoxMoments.Systems

theorem place (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) p := by
  let φ := Int.castRingHom K
  let A := φ.range
  let e : ℤ ≃+* A := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h => φ.injective_int (congrArg Subtype.val h),φ.rangeRestrict_surjective⟩
  have ht : Ideal.span {(p : A)} ≠ ⊤ := by
    intro h
    have hu := (Ideal.span_singleton_eq_top.mp h).map e.symm
    rw [map_natCast,Int.isUnit_iff_natAbs_eq,Int.natAbs_natCast] at hu
    exact hp.ne_one hu
  obtain ⟨V,_,hV⟩ := Ideal.image_subset_nonunits_valuationSubring (K := K) _ ht
  refine ⟨V,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (residue V),residue_eq_zero_iff]
  rw [← ValuationSubring.image_maximalIdeal] at hV
  obtain ⟨v,hv,he⟩ := hV ⟨p,Ideal.subset_span rfl,rfl⟩
  have hvp : v = p := by
    apply Subtype.ext
    change V.subtype v = V.subtype p
    rw [map_natCast]
    exact he.trans (map_natCast A.subtype p)
  exact hvp ▸ hv

theorem cancel_gcd {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (q : ℕ) {d : ℤ} (hd : d ≠ 0) (y : R) (hy : (q : R) ∣ (d : R) * y) :
    ((q / d.gcd q : ℕ) : R) ∣ y := by
  let g := d.gcd q
  have hg : g ≠ 0 := by
    intro he
    have hf : (g : ℤ) ∣ d := Int.gcd_dvd_left _ _
    rw [he, Nat.cast_zero, zero_dvd_iff] at hf
    contradiction
  have hdiv : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right d q)
  have he : (g : R) = d * (d.gcdA q : R) + q * (d.gcdB q : R) := by
    simpa [g] using congrArg (Int.castRingHom R) (Int.gcd_eq_gcd_ab d q)
  have h : (q : R) ∣ g * y := by
    rw [he,add_mul,mul_right_comm (d : R),mul_assoc (q : R)]
    exact dvd_add (dvd_mul_of_dvd_left hy _) (dvd_mul_right _ _)
  have hq : (q : R) = (g : R) * ((q / g : ℕ) : R) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hdiv]
  rw [hq] at h
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hg)).mp h

theorem residual (K : Type*) [Field K] [CharZero K] {q : ℕ} {d : ℤ}
    (hd : d ≠ 0) (hlt : d.natAbs < q) :
    ∃ (p : ℕ) (V : ValuationSubring K), p.Prime ∧ p ∣ q ∧ CharP (ResidueField V) p ∧
    ∀ y : Polynomial V, (q : Polynomial V) ∣ d * y → y.map (residue V) = 0 := by
  have hdiv : d.gcd q ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right d q)
  have hne : q / d.gcd q ≠ 1 := by
    intro he
    have h := Nat.mul_div_cancel' hdiv
    rw [he,mul_one] at h
    have hle := Int.natAbs_le_of_dvd_ne_zero (Int.gcd_dvd_left d q) hd
    rw [Int.natAbs_natCast,h] at hle
    exact hlt.not_ge hle
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨V,hV⟩ := place K hp
  refine ⟨p,V,hp,hpq.trans (Nat.div_dvd_of_dvd hdiv),hV,?_⟩
  intro y hy
  obtain ⟨w,hw⟩ := (Nat.cast_dvd_cast (α := Polynomial V) hpq).trans (cancel_gcd q hd y hy)
  rw [hw,Polynomial.map_mul,Polynomial.map_natCast]
  have hz : (p : Polynomial (ResidueField V)) = 0 := by
    rw [← map_natCast Polynomial.C, CharP.cast_eq_zero _ p,map_zero]
  rw [hz,zero_mul]

end BoxMoments.Systems
