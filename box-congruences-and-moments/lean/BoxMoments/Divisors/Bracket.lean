module

public import BoxMoments.Divisors.Residue
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.LinearCombination

/-!
# The two-variable derivative identity in the coefficient ring

The coefficient derivation and the Euler derivative in the polynomial
variable play different roles. Both use only the product rule.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Divisors

attribute [local instance 2000] Ring.toIntAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {F G : R[X]} {m n : ℕ} {u v : R}

def Levels (u : R) (F : R[X]) : Prop :=
  F.coeff 0 = 1 ∧ ∀ i, 0 < i → u ∣ F.coeff i

theorem Levels.map (h : Levels u F) (f : R →+* S) : Levels (f u) (F.map f) := by
  refine ⟨by rw [coeff_map,h.1,map_one],fun i hi => ?_⟩
  rw [coeff_map]
  exact _root_.map_dvd f (h.2 _ hi)

theorem euler_coefficient (F : R[X]) (i : ℕ) : (euler R F).coeff i = i * F.coeff i := by
  rw [euler_apply]
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem euler_size (h : F.natDegree ≤ m) : (euler R F).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [euler_coefficient,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),mul_zero]

theorem diff_size (h : F.natDegree ≤ m) (D : Derivation ℤ R R) :
    (diff D F).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [diff_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),map_zero]

theorem Levels.euler_dvd (h : Levels u F) : C u ∣ euler R F := by
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
  rw [euler_coefficient]
  rcases i.eq_zero_or_pos with rfl|hi
  · simp
  exact dvd_mul_of_dvd_right (h.2 _ hi) _

theorem Levels.diff_dvd (h : Levels u F) {D : Derivation ℤ R R} (hd : u ∣ D u) :
    C u ∣ diff D F := by
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
  rw [diff_coeff]
  rcases i.eq_zero_or_pos with rfl|hi
  · simp [h.1]
  simpa only [pow_one] using keep_multiple hd 1 (y := F.coeff i) (by simpa using h.2 _ hi)

theorem cancel_constant {z : R} {P : R[X]} (hf : F.coeff 0 = 1)
    (h : C z ∣ P * F) : C z ∣ P := by
  let φ := Ideal.Quotient.mk (Ideal.span {z})
  have he (y : R) : φ y = 0 ↔ z ∣ y :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hz : (P*F).map φ = 0 := by
    ext i
    rw [coeff_map,coeff_zero,he]
    exact (C_dvd_iff_dvd_coeff _ _).mp h i
  rw [Polynomial.map_mul] at hz
  have hr := mem_nonZeroDivisors_of_coeff_mem (p := F.map φ) 0 (by
    rw [coeff_map,hf,map_one]; exact one_mem _)
  have hp := mem_nonZeroDivisors_iff_right.mp hr _ hz
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
  rw [← he,← coeff_map,hp,coeff_zero]

theorem bracket_product (D : Derivation ℤ R R) (F G : R[X]) :
    (euler R G * diff D F - euler R F * diff D G) * F =
      euler R (F*G) * diff D F - euler R F * diff D (F*G) := by
  rw [(euler R).leibniz,(diff D).leibniz]
  simp only [smul_eq_mul]
  ring

theorem bracket_top (D : Derivation ℤ R R)
    (hf : F.natDegree ≤ m) (hg : G.natDegree ≤ n) (hu : Levels u F)
    (hv : Levels v (F*G)) (hdu : u ∣ D u) (hdv : v ∣ D v) :
    u*v ∣ n * G.coeff n * D (F.coeff m) - m * F.coeff m * D (G.coeff n) := by
  have h : C (u*v) ∣ euler R G * diff D F - euler R F * diff D G := by
    apply cancel_constant hu.1
    rw [bracket_product,_root_.map_mul]
    refine dvd_sub ?_ (mul_dvd_mul hu.euler_dvd (hv.diff_dvd hdv))
    rw [mul_comm (C u)]
    exact mul_dvd_mul hv.euler_dvd (hu.diff_dvd hdu)
  have ht := (C_dvd_iff_dvd_coeff _ _).mp h (m+n)
  rwa [coeff_sub,coeff_mul_add_eq_of_natDegree_le (euler_size hf) (diff_size hg _),
    Nat.add_comm,coeff_mul_add_eq_of_natDegree_le (euler_size hg) (diff_size hf _),
    euler_coefficient,euler_coefficient,diff_coeff,diff_coeff] at ht

end BoxMoments.Divisors
