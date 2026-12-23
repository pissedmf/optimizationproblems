module

public import BoxMoments.Discrepancy.Integral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

/-!
# The polar part of a pullback of a logarithmic differential
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Discrepancy

variable {k R K : Type*} [CommRing k] [CommRing R] [Algebra k R] [Field K]
    (φ : R →+* K) (D : Derivation k R R) (t : R)

theorem scaled (m : ℕ) : t * D (t^m) = m * t^m * D t := by
  cases m with
  | zero => simp
  | succ m =>
    rw [D.leibniz_pow,Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul,pow_succ]
    ring

theorem log_pow (ht : φ t ≠ 0) (m : ℕ) :
    φ (D (t^m)) / φ (t^m) = φ (m : R) / φ t * φ (D t) := by
  have he := congrArg φ (scaled D t m)
  simp only [map_mul,map_pow] at he
  rw [map_pow φ,div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero _ ht) ht]
  rw [mul_comm,he]
  ring

theorem log_unit (ht : φ t ≠ 0) (m : ℕ) (u : Rˣ) :
    φ (D (t^m * (u:R))) / φ (t^m * (u:R)) =
      φ ((↑u⁻¹:R) * D u) + φ (m : R) / φ t * φ (D t) := by
  have hu : φ (u:R) ≠ 0 := (u.isUnit.map φ).ne_zero
  have hu' : φ (↑u⁻¹:R) = (φ (u:R))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]
  have hp : φ (t^m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht
  rw [← log_pow φ D t ht m,D.leibniz,smul_eq_mul,smul_eq_mul,map_add,
    map_mul φ,map_mul φ,map_mul φ,map_mul φ,hu']
  field_simp

end BoxMoments.Discrepancy
