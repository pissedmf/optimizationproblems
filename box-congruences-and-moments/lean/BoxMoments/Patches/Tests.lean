module

public import BoxMoments.Patches.Integral
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Substitution and local tests on a parametrized set

For an integral form the value at an integral pair can be checked in the
integers, in a residue ring or at the corresponding prime using its norm.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

theorem map_substitute {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x y : R) (G : Form) :
    φ (substitute x y G) = substitute (φ x) (φ y) G := by
  have he : φ.comp (substitute x y) = substitute (φ x) (φ y) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) fun i => ?_
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl <;> simp
  exact DFunLike.congr_fun he G

variable {G : Form} {p e N d D : ℕ} {P Q : ℚ[X]} {U V : ℤ[X]} {z : ℤ × ℤ}

theorem degree_substitute (hg : G.totalDegree ≤ d) (hp : P.natDegree ≤ D)
    (hq : Q.natDegree ≤ D) : (substitute P Q G).natDegree ≤ d * D := by
  rw [substitute, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hd : ∀ i, (![P,Q] i).natDegree ≤ D := by
    intro i
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · exact hp
    · exact hq
  refine natDegree_mul_le.trans ?_
  rw [Int.coe_castRingHom]
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_
    (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hg)))
  rw [Finsupp.sum, sum_mul]
  exact sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hd _))

theorem satisfies_iff : satisfies N G z ↔ (N : ℤ) ∣ substitute z.1 z.2 G := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := map_substitute (Int.castRingHom (ZMod N)) z.1 z.2 G
  exact iff_of_eq (congrArg (· = 0) he.symm)

theorem identity_iff :
    identityMod N G U V ↔ ∀ i, (N : ℤ) ∣ (substitute U V G).coeff i := by
  have he : reduce N (substitute U V G) = substitute (reduce N U) (reduce N V) G :=
    map_substitute (mapRingHom (Int.castRingHom (ZMod N))) _ _ _
  have eq_iff (p q : Polynomial (ZMod N)) : p = q ↔ ∀ i, p.coeff i = q.coeff i :=
    by simp [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  rw [identityMod, ← he, eq_iff]
  simp only [reduce,coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem assemble_identity (hn : 0 < N)
    (h : ∀ p ∈ N.primeFactors, identityMod (p^N.factorization p) G U V) : identityMod N G U V := by
  apply identity_iff.mpr
  intro i
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  rcases k with _ | k
  · simp
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (Nat.succ_ne_zero k)).trans hk, hn.ne'⟩
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn.ne').mp hk)).trans
    (Int.natCast_dvd.mp (identity_iff.mp (h _ hmem) i))

def tolerance (p e : ℕ) := (p : ℚ)^(-(e : ℤ))

theorem test_value [Fact p.Prime] (h : satisfies (p^e) G z) {x : ℤ}
    (hx : P.eval (x : ℚ) = (z.1 : ℚ)) (hy : Q.eval (x : ℚ) = (z.2 : ℚ)) :
    padicNorm p ((substitute P Q G).eval (x : ℚ)) ≤ tolerance p e := by
  have he : (substitute P Q G).eval (x : ℚ) = substitute (P.eval (x : ℚ)) (Q.eval (x : ℚ)) G :=
    map_substitute (evalRingHom (x : ℚ)) _ _ _
  rw [he,hx,hy]
  have ht := padicNorm.dvd_iff_norm_le.mp (satisfies_iff.mp h)
  have he' : (↑(substitute z.1 z.2 G) : ℚ) = substitute (z.1 : ℚ) (z.2 : ℚ) G :=
    map_substitute (Int.castRingHom ℚ) _ _ _
  rw [← he']
  exact ht

theorem test_identity [Fact p.Prime] {x r : ℤ} (hu : liftQ U = P.comp (affine x r))
    (hv : liftQ V = Q.comp (affine x r))
    (h : Bounded (padicNorm p) ((substitute P Q G).comp (affine x r)) (tolerance p e)) :
    identityMod (p^e) G U V := by
  have he : liftQ (substitute U V G) = (substitute P Q G).comp (affine x r) := by
    have h1 : liftQ (substitute U V G) = substitute (liftQ U) (liftQ V) G :=
      map_substitute (mapRingHom (Int.castRingHom ℚ)) _ _ _
    rw [h1,hu,hv]
    exact (map_substitute (compRingHom (affine x r)) P Q G).symm
  apply identity_iff.mpr
  intro i
  apply padicNorm.dvd_iff_norm_le.mpr
  rw [← lift_coeff,he]
  exact h i

end BoxMoments.Patch
