module

public import ModularHyperbolas.Local
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Combining the local equations

The opening step of §7 uses the Chinese remainder theorem before applying
the support lemma of §3. We combine whole coefficient lists, bounding each
chosen integer coefficient and the degree in every variable. The resulting
polynomial has the specified congruences and smooth reductions at every site.
-/

@[expose] public section

namespace ModularHyperbolas

open MvPolynomial

variable {n q : ℕ}

/-- Choose one integral representative of a family of residue polynomials.
A monomial used by the representative already occurs in some local support. -/
theorem crt_polynomial (hq : q ≠ 0)
    (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p))) :
    ∃ P : MvPolynomial (Fin n) ℤ,
      (∀ m, 0 ≤ P.coeff m ∧ P.coeff m < q) ∧
      (∀ m ∈ P.support, ∃ p ∈ q.primeFactors, m ∈ (G p).support) ∧
      ∀ p ∈ q.primeFactors,
        MvPolynomial.map (Int.castRingHom (ZMod (p ^ q.factorization p))) P = G p := by
  have : NeZero q := ⟨hq⟩
  let e := ZMod.equivPi q hq
  let t := q.primeFactors.biUnion fun p => (G p).support
  let b (m : Fin n →₀ ℕ) := e.symm (fun p => (G p).coeff m)
  let P : MvPolynomial (Fin n) ℤ := ∑ m ∈ t, monomial m ((b m).val : ℤ)
  have hcoeff (m) : P.coeff m = if m ∈ t then ((b m).val : ℤ) else 0 := by
    simp only [P, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro m
    rw [hcoeff]
    split
    · exact ⟨Int.natCast_nonneg _, Nat.cast_lt.mpr (b m).val_lt⟩
    · exact ⟨le_rfl, by exact_mod_cast Nat.pos_of_ne_zero hq⟩
  · intro m hm
    suffices m ∈ t from Finset.mem_biUnion.mp this
    by_contra h
    exact mem_support_iff.mp hm ((hcoeff m).trans (ite_eq_right h))
  · intro p hp
    ext m
    rw [coeff_map, hcoeff]
    by_cases h : m ∈ t
    · rw [ite_eq_left h, map_natCast]
      have hb := e.apply_symm_apply (fun i => (G i).coeff m)
      change e (b m) = _ at hb
      rw [← ZMod.natCast_zmod_val (b m), map_natCast] at hb
      exact congrFun hb ⟨p, hp⟩
    · rw [ite_eq_right h, map_zero, eq_comm, ← notMem_support_iff]
      exact fun hm => h (Finset.mem_biUnion.mpr ⟨p, hp, hm⟩)

/-- Reduction modulo a divisor factors through the first reduction. -/
private theorem reduce_again {r s : ℕ} (h : r ∣ s) (P : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.map (ZMod.castHom h (ZMod r))
        (MvPolynomial.map (Int.castRingHom (ZMod s)) P) =
      MvPolynomial.map (Int.castRingHom (ZMod r)) P := by
  rw [map_map, RingHom.ext_int ((ZMod.castHom h (ZMod r)).comp (Int.castRingHom _))
    (Int.castRingHom (ZMod r))]

/-- The reduction in §7 to the arithmetic hypotheses of the support lemma.
Every local family admits a single polynomial of total degree at most `∑ i, d i`
whose value vanishes modulo `q` and whose gradient is nonzero modulo each
prime divisor at all the given sites. -/
theorem crt_sites (hq : 2 ≤ q) (d : Fin n → ℕ) (F : ℕ → MvPolynomial (Fin n) ℤ)
    (S : Finset (Fin n → ℤ)) (hS : ∀ x ∈ S, LocalConditions q d F x) :
    ∃ P : MvPolynomial (Fin n) ℤ, P.totalDegree ≤ ∑ i, d i ∧
      (∀ i, P.degreeOf i ≤ d i) ∧ (∀ m, 0 ≤ P.coeff m ∧ P.coeff m < q) ∧
      ∀ x ∈ S, (eval x P : ZMod q) = 0 ∧
        ∀ p : ℕ, p.Prime → p ∣ q → ∃ i, (eval x (pderiv i P) : ZMod p) ≠ 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, by simp, by simp, ?_, by simp⟩
    intro m
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    exact ⟨le_rfl, by exact_mod_cast (show 0 < q by omega)⟩
  have hq' : q ≠ 0 := by omega
  let G (p : ℕ) := MvPolynomial.map (Int.castRingHom (ZMod (p ^ q.factorization p))) (F p)
  obtain ⟨P, hcoeff, hsupp, hred⟩ := crt_polynomial hq' G
  have hlocal (x) (hx : x ∈ S) (p) (hp : p ∈ q.primeFactors) :
      (∀ i, (G p).degreeOf i ≤ d i) ∧
        eval (fun j => (x j : ZMod (p ^ q.factorization p))) (G p) = 0 ∧
        ∃ i, eval (fun j => (x j : ZMod p))
          (pderiv i (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p))) ≠ 0 := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have he := hprime.factorization_pos_of_dvd hq' hdvd
    have hpow : p ^ q.factorization p ∣ q :=
      (hprime.pow_dvd_iff_le_factorization hq').mpr le_rfl
    have hmax : ¬ p ^ (q.factorization p + 1) ∣ q := by
      rw [hprime.pow_dvd_iff_le_factorization hq']
      exact Nat.not_succ_le_self _
    obtain ⟨hdeg, heval, hderiv, _⟩ := hS x hx p _ hprime he hpow hmax
    exact ⟨hdeg, heval, hderiv⟩
  have hdeg (i) : P.degreeOf i ≤ d i := by
    apply degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨p, hp, hmp⟩ := hsupp m hm
    exact degreeOf_le_iff.mp ((hlocal x₀ hx₀ p hp).1 i) m hmp
  refine ⟨P, ?_, hdeg, hcoeff, ?_⟩
  · apply Finset.sup_le
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun i _ => degreeOf_le_iff.mp (hdeg i) m hm
  intro x hx
  constructor
  · apply (ZMod.equivPi q hq').injective
    rw [map_zero, map_intCast]
    funext p
    rw [Pi.zero_apply, Pi.intCast_apply]
    change Int.castRingHom _ (eval x P) = 0
    rw [map_eval, hred p p.property]
    exact (hlocal x hx p p.property).2.1
  · intro p hp hdvd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hq'⟩
    have he := hp.factorization_pos_of_dvd hq' hdvd
    have hp' : MvPolynomial.map (Int.castRingHom (ZMod p)) P =
        MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) := by
      rw [← reduce_again (dvd_pow_self p he.ne') P, hred p hmem]
      exact reduce_again _ _
    obtain ⟨i, hi⟩ := (hlocal x hx p hmem).2.2
    refine ⟨i, ?_⟩
    change Int.castRingHom (ZMod p) (eval x (pderiv i P)) ≠ 0
    rw [map_eval, ← pderiv_map, hp']
    exact hi

end ModularHyperbolas
