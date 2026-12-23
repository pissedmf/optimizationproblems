module

public import BoxMoments.Patches.Assemble

/-!
# Merging smooth congruences at different primes

Each summand is multiplied by the complementary part of the
modulus. At the chosen prime the multiplier is a unit and all
other summands, including their derivatives, vanish.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Patch

def RegularAt (p : ℕ) (G : Form) (z : ℤ × ℤ) :=
  ∃ i : Fin 2, substitute (z.1 : ZMod p) (z.2 : ZMod p) (pderiv i G) ≠ 0

def LocalForms (N d : ℕ) (E : Finset (ℤ × ℤ)) :=
  ∀ p ∈ N.primeFactors, ∃ G : Form, G.totalDegree ≤ d ∧
    ∀ z ∈ E, satisfies (p^N.factorization p) G z ∧ RegularAt p G z

variable {p r N d : ℕ} {G : Form} {z : ℤ × ℤ} {E : Finset (ℤ × ℤ)}

def cofactor (N p : ℕ) := N / p^N.factorization p

theorem cofactor_dvd (hp : p ∈ N.primeFactors) (hr : r ∈ N.primeFactors) (hne : r ≠ p) :
    p ∣ cofactor N r := by
  have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hr)).mpr hne.symm
  apply (hc.pow_right (N.factorization r)).dvd_of_dvd_mul_left
  rw [cofactor,Nat.ordProj_mul_ordCompl_eq_self]
  exact Nat.dvd_of_mem_primeFactors hp

theorem multiply_mod (p : ℕ) (h : satisfies (p^N.factorization p) G z) :
    (N:ℤ) ∣ substitute z.1 z.2 (C (cofactor N p:ℤ) * G) := by
  rw [_root_.map_mul,substitute_C,Int.cast_id]
  have h' := mul_dvd_mul (dvd_refl (cofactor N p:ℤ)) (satisfies_iff.mp h)
  rwa [← Nat.cast_mul,mul_comm,cofactor,Nat.ordProj_mul_ordCompl_eq_self] at h'

theorem regular_sum (hp : p ∈ N.primeFactors) (F : ℕ → Form) (h : RegularAt p (F p) z) :
    RegularAt p (∑ r ∈ N.primeFactors, C (cofactor N r:ℤ) * F r) z := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  simp only [_root_.map_sum,Derivation.leibniz,pderiv_C,smul_eq_mul,mul_zero,add_zero,
    _root_.map_mul,substitute_C,Int.cast_natCast]
  rw [sum_eq_single_of_mem p hp]
  · have hu : IsUnit (cofactor N p : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr
        (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp)
          (Nat.mem_primeFactors.mp hp).2.2).symm
    intro he
    exact hi (hu.mul_right_inj.mp (he.trans (mul_zero _).symm))
  intro r hr hn
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (cofactor_dvd hp hr hn),zero_mul]

theorem LocalForms.merge (h : LocalForms N d E) (hn : N ≠ 0) :
    ∃ G : Form, G.totalDegree ≤ d ∧ ∀ z ∈ E, satisfies N G z ∧ smooth N G z := by
  choose! F hf hv using h
  refine ⟨∑ p ∈ N.primeFactors, C (cofactor N p:ℤ) * F p,
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p hp => ?_),?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hf p hp)
  intro z hz
  constructor
  · rw [satisfies_iff,_root_.map_sum]
    exact Finset.dvd_sum fun p hp => multiply_mod p (hv p hp z hz).1
  intro p hp hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  exact regular_sum hmem F (hv _ hmem _ hz).2

end BoxMoments.Patch
