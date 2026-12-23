module

public import BoxMoments.Analysis.Mixed
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Coefficient arrays, partial top coefficients and polynomial evaluation

Coordinates of an array outside the chosen exponent set are ignored.
The link to mathlib's multivariate polynomials, including the individual
degree bound and exact coefficient formula, is proved below.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

/-- A coefficient array. The finite support window is a separate parameter. -/
abbrev Coeff (ι R : Type*) := (ι → ℕ) → R

namespace Grid

variable {ι R S κ : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring S]

def rect (d : ι → ℕ) := box (fun i => range (d i + 1))

@[simp] theorem mem_rect {d e : ι → ℕ} : e ∈ rect d ↔ ∀ i, e i ≤ d i := by
  simp only [rect, mem_box, mem_range, Nat.lt_succ_iff]

/-- The actual polynomial, with possible zero coefficients on the window. -/
def poly (Λ : Finset (ι → ℕ)) (c : Coeff ι R) : MvPolynomial ι R :=
  ∑ e ∈ Λ, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (c e)

theorem coeff_poly (Λ : Finset (ι → ℕ)) (c : Coeff ι R) (e : ι → ℕ) :
    (poly Λ c).coeff (Finsupp.equivFunOnFinite.symm e) =
      if e ∈ Λ then c e else 0 := by
  simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Equiv.apply_eq_iff_eq, sum_ite_eq]

theorem degree_poly (d : ι → ℕ) (c : Coeff ι R) (i : ι) :
    (poly (rect d) c).degreeOf i ≤ d i := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [MvPolynomial.mem_support_iff, coeff_poly] at hm
  split_ifs at hm with he
  · exact mem_rect.mp he i
  contradiction

/-- Every polynomial of these multidegrees occurs. -/
theorem poly_coeff (d : ι → ℕ) (P : MvPolynomial ι R)
    (h : ∀ i, P.degreeOf i ≤ d i) :
    poly (rect d) (fun e => P.coeff (Finsupp.equivFunOnFinite.symm e)) = P := by
  apply MvPolynomial.ext
  intro m
  obtain ⟨e, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [coeff_poly]
  split_ifs with he
  · rfl
  symm
  by_contra hn
  exact he (mem_rect.mpr fun i => MvPolynomial.degreeOf_le_iff.mp (h i) _
    (MvPolynomial.mem_support_iff.mpr hn))

/-- Evaluation in a possibly larger ring. -/
def value (Λ : Finset (ι → ℕ)) (c : Coeff ι R) (f : R →+* S) (x : ι → S) : S :=
  ∑ e ∈ Λ, f (c e) * ∏ i, x i ^ e i

omit [DecidableEq ι] in
theorem eval_poly (Λ : Finset (ι → ℕ)) (c : Coeff ι R) (f : R →+* S) (x : ι → S) :
    MvPolynomial.eval₂Hom f x (poly Λ c) = value Λ c f x := by
  rw [poly, value, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- The monomial multiplier in a partial coefficient. -/
def factor (d : ι → ℕ) (J : Finset ι) (x : ι → R) (i : ι) (k : ℕ) : R :=
  if i ∈ J then (if k = d i then 1 else 0) else x i ^ k

/-- Extract the top power in every variable in J and evaluate the rest at x. -/
def top (d : ι → ℕ) (c : Coeff ι R) (J : Finset ι) (x : ι → R) : R :=
  ∑ e ∈ rect d, c e * ∏ i, factor d J x i (e i)

theorem top_empty (d : ι → ℕ) (c : Coeff ι R) (x : ι → R) :
    top d c ∅ x = value (rect d) c (RingHom.id R) x := by
  simp [top, factor, value]

theorem top_full (d : ι → ℕ) (c : Coeff ι R) (x : ι → R) :
    top d c univ x = c d := by
  rw [top, sum_eq_single_of_mem d (mem_rect.mpr fun _ => le_rfl)]
  · simp [factor]
  · intro e _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (by simp [factor, hi]), mul_zero]

theorem top_sum (d : ι → ℕ) (s : Finset κ) (c : κ → Coeff ι R) (J : Finset ι) (x : ι → R) :
    top d (∑ j ∈ s, c j) J x = ∑ j ∈ s, top d (c j) J x := by
  simp only [top, Finset.sum_apply, sum_mul]
  rw [sum_comm]

theorem top_scale (d : ι → ℕ) (a : R) (c : Coeff ι R) (J : Finset ι) (x : ι → R) :
    top d (fun e => a * c e) J x = a * top d c J x := by
  simp only [top, mul_sum, mul_assoc]

theorem top_sub {T : Type*} [CommRing T] (d : ι → ℕ) (c f : Coeff ι T)
    (J : Finset ι) (x : ι → T) :
    top d (c - f) J x = top d c J x - top d f J x := by
  simp only [top, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem top_map (d : ι → ℕ) (c : Coeff ι R) (J : Finset ι) (x : ι → R) (f : R →+* S) :
    f (top d c J x) = top d (fun e => f (c e)) J (fun i => f (x i)) := by
  simp only [top, map_sum, map_mul, map_prod, factor, apply_ite f, map_zero, map_one, map_pow]

/-- Coefficients of a product of separate univariate polynomials. -/
def separate (P : ι → Polynomial R) : Coeff ι R := fun e => ∏ i, (P i).coeff (e i)

theorem value_separate (d : ι → ℕ) (P : ι → Polynomial R)
    (h : ∀ i, (P i).natDegree ≤ d i) (f : R →+* S) (x : ι → S) :
    value (rect d) (separate P) f x = ∏ i, Polynomial.eval₂ f (x i) (P i) := by
  have he (i : ι) := Polynomial.eval₂_eq_sum_range' f (Nat.lt_succ_of_le (h i)) (x i)
  rw [prod_congr (s₁ := univ) rfl (fun i _ => he i), prod_univ_sum]
  simp only [value, separate, rect, box, map_prod, prod_mul_distrib]

theorem top_separate (d : ι → ℕ) (P : ι → Polynomial R)
    (h : ∀ i, (P i).natDegree ≤ d i) (J : Finset ι) (x : ι → R) :
    top d (separate P) J x =
      ∏ i, if i ∈ J then (P i).coeff (d i) else Polynomial.eval (x i) (P i) := by
  calc
    _ = ∏ i, ∑ k ∈ range (d i + 1), (P i).coeff k * factor d J x i k := by
      simp only [prod_univ_sum, top, separate, rect, box, prod_mul_distrib]
    _ = _ := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ J
      · simp [factor, hi, mul_ite]
      · simp only [factor, ite_eq_right hi, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h i))]

end Grid

end BoxMoments
