module

public import ModularHyperbolas.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Local polynomial conditions and unit products

For Theorem 1.3, `F p` is an integral lift, indexed by the underlying prime.
Degree and congruence are checked after reduction modulo the full prime power.
Smoothness and the condition on polynomial curves are checked in characteristic
`p`. Points here have already been translated, so the equation defining a fibre
of multiplication is independent of the box origin.
-/

@[expose] public section

namespace ModularHyperbolas

open MvPolynomial

variable {n : ℕ}

/-- Every polynomial parametrization of the hypersurface through `z` is constant.
Equality is in the polynomial ring, including in positive characteristic. -/
def NoPolynomialCurve {K : Type*} [Field K] (f : MvPolynomial (Fin n) K)
    (z : Fin n → K) : Prop :=
  ∀ u : Fin n → Polynomial (AlgebraicClosure K),
    (∀ i, Polynomial.eval 0 (u i) = algebraMap K (AlgebraicClosure K) (z i)) →
    eval₂Hom (Polynomial.C.comp (algebraMap K (AlgebraicClosure K))) u f = 0 →
    ∀ i, ∃ a : AlgebraicClosure K, u i = Polynomial.C a

/-- The hypotheses on an individual site in Theorem 1.3, for each exact
prime power dividing `q`. No comparison of the reductions of different sites
is required. -/
def LocalConditions (q : ℕ) (d : Fin n → ℕ) (F : ℕ → MvPolynomial (Fin n) ℤ)
    (x : Fin n → ℤ) : Prop :=
  ∀ (p e : ℕ) (hp : p.Prime), 0 < e → p ^ e ∣ q → ¬ p ^ (e + 1) ∣ q →
    letI : Fact p.Prime := ⟨hp⟩
    let f := MvPolynomial.map (Int.castRingHom (ZMod (p ^ e))) (F p)
    let g := MvPolynomial.map (Int.castRingHom (ZMod p)) (F p)
    (∀ i, f.degreeOf i ≤ d i) ∧
      eval (fun i => (x i : ZMod (p ^ e))) f = 0 ∧
      (∃ i, eval (fun j => (x j : ZMod p)) (pderiv i g) ≠ 0) ∧
      NoPolynomialCurve g (fun i => (x i : ZMod p))

/-- The same requirements stated directly for polynomials over residue rings.
At a prime divisor `p`, the local modulus is `p ^ q.factorization p`. -/
def ResidueConditions (q : ℕ) (d : Fin n → ℕ)
    (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p)))
    (x : Fin n → ℤ) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (he : 0 < q.factorization p),
    letI : Fact p.Prime := ⟨hp⟩
    let g := MvPolynomial.map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) (G p)
    (∀ i, (G p).degreeOf i ≤ d i) ∧
      eval (fun i => (x i : ZMod (p ^ q.factorization p))) (G p) = 0 ∧
      (∃ i, eval (fun j => (x j : ZMod p)) (pderiv i g) ≠ 0) ∧
      NoPolynomialCurve g (fun i => (x i : ZMod p))

/-- Integral lifts impose no restriction on the family of local polynomials.
One choice of lifts works for every degree bound and every integer site. -/
theorem lift_local {q : ℕ} (hq : 2 ≤ q)
    (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p))) :
    ∃ F : ℕ → MvPolynomial (Fin n) ℤ, ∀ (d : Fin n → ℕ) (x : Fin n → ℤ),
      LocalConditions q d F x ↔ ResidueConditions q d G x := by
  have hq' : q ≠ 0 := by omega
  have lifts : ∀ p : ℕ, ∃ f : MvPolynomial (Fin n) ℤ,
      MvPolynomial.map (Int.castRingHom (ZMod (p ^ q.factorization p))) f = G p :=
    fun p => MvPolynomial.map_surjective _ ZMod.intCast_surjective (G p)
  choose F hF using lifts
  have hred (p : ℕ) (he : 0 < q.factorization p) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) =
        MvPolynomial.map (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) (G p) := by
    rw [← hF p, map_map, RingHom.ext_int ((ZMod.castHom (dvd_pow_self p he.ne')
      (ZMod p)).comp (Int.castRingHom _)) (Int.castRingHom (ZMod p))]
  refine ⟨F, fun d x => ?_⟩
  constructor
  · intro h p hp he
    have hpe : p ^ q.factorization p ∣ q := (hp.pow_dvd_iff_le_factorization hq').mpr le_rfl
    have hmax : ¬ p ^ (q.factorization p + 1) ∣ q := by
      rw [hp.pow_dvd_iff_le_factorization hq']
      exact Nat.not_succ_le_self _
    specialize h p _ hp he hpe hmax
    simp only [hF p, hred p he] at h
    exact h
  · intro h p e hp he hpe hmax
    rw [hp.pow_dvd_iff_le_factorization hq'] at hpe hmax
    have heq : e = q.factorization p := by omega
    subst e
    simp only [hF p, hred p he]
    exact h p hp he

section UnitEquation

variable {R : Type*} [CommRing R]

/-- The equation for a fibre of multiplication in `n` variables. -/
noncomputable def unitEquation (n : ℕ) (r : R) : MvPolynomial (Fin n) R :=
  (∏ i : Fin n, X i) - C r

@[simp]
theorem map_unitEquation {S : Type*} [CommRing S] (φ : R →+* S) (r : R) :
    MvPolynomial.map φ (unitEquation n r) = unitEquation n (φ r) := by
  simp [unitEquation]

/-- Multidegree at most one holds over rings with zero divisors as well. -/
theorem unitEquation_degree [Nontrivial R] (r : R) (i : Fin n) :
    (unitEquation n r).degreeOf i ≤ 1 := by
  rw [unitEquation, sub_eq_add_neg, ← map_neg]
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_prod_le i _ _).trans ?_
    simp [degreeOf_X]
  · simp only [degreeOf_C,zero_le]

/-- The product of a coordinate with the corresponding partial derivative
recovers the complete product, in every characteristic. -/
theorem unitEquation_partial [Nontrivial R] (r : R) (i : Fin n) :
    X i * pderiv i (unitEquation n r) = ∏ j : Fin n, X j := by
  have h : pderiv i (∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin n) R)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hi
    have := vars_prod X hi
    simp at this
  rw [unitEquation, map_sub, pderiv_C, sub_zero,
    ← Finset.mul_prod_erase Finset.univ X (Finset.mem_univ i), pderiv_mul, h,
    pderiv_X_self, one_mul, mul_zero, add_zero]

/-- All partials are nonzero at each site on a nonzero fibre. -/
theorem unitEquation_smooth {r : R} [Nontrivial R] (hr : r ≠ 0) {z : Fin n → R}
    (hz : ∏ i, z i = r) (i : Fin n) :
    eval z (pderiv i (unitEquation n r)) ≠ 0 := by
  intro hi
  have h := congrArg (eval z) (unitEquation_partial r i)
  simp only [map_mul, hi, mul_zero, map_prod, eval_X, hz] at h
  exact hr h.symm

/-- A product equal to a nonzero constant forces each factor to be a unit
in the univariate polynomial ring. This includes inseparable substitutions. -/
theorem unitEquation_noCurve {K : Type*} [Field K] {r : K} (hr : r ≠ 0)
    (z : Fin n → K) : NoPolynomialCurve (unitEquation n r) z := by
  intro u _ hu i
  let φ := Polynomial.C.comp (algebraMap K (AlgebraicClosure K))
  have heq : ∏ j, u j = φ r := by
    simpa only [unitEquation, map_sub, map_prod, eval₂Hom_X', eval₂Hom_C, sub_eq_zero]
      using hu
  have hprod : IsUnit (∏ j, u j) := heq.symm ▸ (isUnit_iff_ne_zero.mpr hr).map φ
  have hfactor := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem u (Finset.mem_univ i)) hprod
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp hfactor
  exact ⟨a, ha.symm⟩

end UnitEquation

/-- The local verification needed to specialize Theorem 1.3 to Theorem 1.1.
A single integral polynomial works simultaneously at all prime powers. -/
theorem unit_local {q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (c : (ZMod q)ˣ) :
    ∃ F : ℕ → MvPolynomial (Fin n) ℤ, ∀ x : Fin n → ℤ,
      (∏ i, (x i : ZMod q)) = (c : ZMod q) → LocalConditions q (fun _ => 1) F x := by
  have : NeZero q := ⟨by omega⟩
  let r : ℤ := (c : ZMod q).val
  refine ⟨fun _ => unitEquation n r, ?_⟩
  intro x hx p e hp he hpe _
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' hp.one_lt⟩
  have hr : (r : ZMod q) = (c : ZMod q) := by
    rw [show r = ((c : ZMod q).val : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod (m : ℕ) (hm : m ∣ q) : (∏ i, (x i : ZMod m)) = (r : ZMod m) := by
    have h := congrArg (ZMod.castHom hm (ZMod m)) (hx.trans hr.symm)
    simpa only [map_prod, map_intCast] using h
  have hpq : p ∣ q := (dvd_pow_self p he.ne').trans hpe
  have hunit : IsUnit (r : ZMod q) := hr.symm ▸ c.isUnit
  have hne : (r : ZMod p) ≠ 0 := by
    simpa only [map_intCast] using (hunit.map (ZMod.castHom hpq (ZMod p))).ne_zero
  simp only [map_unitEquation, Int.coe_castRingHom]
  refine ⟨unitEquation_degree _, ?_, ⟨⟨0, hn⟩, unitEquation_smooth hne (hmod p hpq) _⟩,
    unitEquation_noCurve hne _⟩
  simp only [unitEquation, map_sub, map_prod, eval_X, eval_C, sub_eq_zero]
  exact hmod _ hpe

end ModularHyperbolas
