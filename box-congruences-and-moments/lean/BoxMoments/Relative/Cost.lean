module

public import BoxMoments.Parameters.Order
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Clearing poles of an integral polynomial

If each coordinate has pole order at most s, a polynomial of total
degree b has pole order at most bs. The valuation of zero is infinite,
so zero coefficients and zero evaluations require no exclusions.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Relative

open Poles

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

theorem product_order {a : ι → F} {b : ι → ℤ} (s : Finset ι)
    (h : ∀ i ∈ s, ↑(b i) ≤ P.v (a i)) : ↑(∑ i ∈ s, b i) ≤ P.v (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.v.map_one]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,WithTop.coe_add,P.v.map_mul]
    exact add_le_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem power_order {x : F} {s : ℤ} (h : ↑s ≤ P.v x) (m : ℕ) :
    ↑((m:ℤ) * s) ≤ P.v (x^m) := by
  rw [← nsmul_eq_mul,WithTop.coe_nsmul,P.v.map_pow]
  exact nsmul_le_nsmul_right h _

theorem polynomial_order (x : ι → F) (f : MvPolynomial ι ℤ) {s : ℤ} (hs : 0 ≤ s)
    (hx : ∀ i, ↑(-s) ≤ P.v (x i)) {b : ℕ} (hb : f.totalDegree ≤ b) :
    ↑(-((b:ℤ) * s)) ≤ P.v (eval₂Hom (Int.castRingHom F) x f) := by
  have ht (d : ι →₀ ℕ) (hd : d ∈ f.support) :
      ↑(-((b:ℤ) * s)) ≤ P.v ((Int.castRingHom F) (f.coeff d) *
        ∏ i ∈ d.support, x i ^ d i) := by
    have hc : 0 ≤ P.v ((Int.castRingHom F) (f.coeff d)) := by
      simpa [Place.atLeast] using P.atLeast_const ((f.coeff d : ℤ) : k)
    have hd' : (∑ i ∈ d.support, (d i:ℤ)) ≤ (b:ℤ) := by
      exact_mod_cast (le_totalDegree hd).trans hb
    rw [P.v.map_mul]
    refine le_trans ?_ (le_add_of_nonneg_left hc)
    refine le_trans ?_ (product_order P d.support (b := fun i => (d i:ℤ)*(-s))
      (a := fun i => x i ^ d i) (fun i _ => power_order P (hx i) _))
    rw [WithTop.coe_le_coe,← sum_mul,mul_neg,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hd' hs
  rw [coe_eval₂Hom,eval₂_eq]
  suffices he : ∀ t : Finset (ι →₀ ℕ), t ⊆ f.support →
      ↑(-((b:ℤ) * s)) ≤ P.v (∑ d ∈ t, (Int.castRingHom F) (f.coeff d) *
        ∏ i ∈ d.support, x i ^ d i) from he _ (Subset.refl _)
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => simp [P.v.map_zero]
  | @insert d t hd ih =>
    intro h
    rw [sum_insert hd]
    exact P.v.map_le_add (ht d (h (mem_insert_self ..))) (ih (subset_trans (subset_insert ..) h))

end BoxMoments.Relative
