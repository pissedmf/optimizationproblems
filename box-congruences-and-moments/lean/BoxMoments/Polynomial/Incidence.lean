module

public import BoxMoments.Polynomial.Specialization
public import BoxMoments.Polynomial.Paths

/-!
# A universal family of bounded polynomial paths

The coefficient variables are indexed by the original coordinates and
0 through K. Coefficients of the substituted equations cut out exactly
the paths through the chosen integral point. The finite characteristic
implication follows by specializing each positive-degree coefficient.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open BoxMoments.Specialization

namespace BoxMoments.Path

variable {ι R S : Type*} [CommRing R] [CommRing S] {K : ℕ}

abbrev Slots (ι : Type*) (K : ℕ) := ι × Fin (K+1)

/-- Decode the coefficient table, allowing all degrees up to the cutoff. -/
def paths (z : Slots ι K → R) (i : ι) :=
  ∑ k : Fin (K+1), C (z (i,k)) * X^k.val

theorem paths_coeff (z : Slots ι K → R) (i : ι) (k : Fin (K+1)) :
    (paths z i).coeff k.val = z (i,k) := by
  rw [paths, finsetSum_coeff, sum_eq_single_of_mem k (mem_univ _)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (Fin.val_ne_of_ne hj.symm)]

theorem paths_degree (z : Slots ι K → R) (i : ι) :
    (paths z i).natDegree ≤ K := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [paths, finsetSum_coeff]
  refine sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem paths_surjective (u : ι → Polynomial R) (h : ∀ i, (u i).natDegree ≤ K) :
    paths (fun s : Slots ι K => (u s.1).coeff s.2.val) = u := by
  funext i
  ext n
  by_cases hn : n ≤ K
  · exact paths_coeff _ i ⟨n, Nat.lt_succ_of_le hn⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((paths_degree _ _).trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt ((h _).trans_lt (lt_of_not_ge hn))]

theorem map_paths (z : Slots ι K → R) (i : ι) (f : R →+* S) :
    (paths z i).map f = paths (f ∘ z) i := by
  simp [paths, Polynomial.map_sum]

theorem paths_constant (z : Slots ι K → R) (i : ι) :
    (paths z i).natDegree = 0 ↔ ∀ k : Fin K, z (i,k.succ) = 0 := by
  constructor
  · intro h k
    rw [← paths_coeff z i k.succ]
    exact coeff_eq_zero_of_natDegree_lt (by rw [h]; exact Nat.succ_pos _)
  · intro h
    apply Nat.eq_zero_of_le_zero
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    by_cases hj : j < K
    · exact (paths_coeff z i (Fin.succ ⟨j, hj⟩)).trans (h _)
    · exact coeff_eq_zero_of_natDegree_lt ((paths_degree _ _).trans_lt (by omega))

variable [Fintype ι] {Λ : Finset (ι → ℕ)} {F : List (Coeff ι ℤ)} {x : ι → ℤ}

/-- The integer equation, with coefficients mapped into the evaluation ring. -/
def integralValue (Λ : Finset (ι → ℕ)) (f : Coeff ι ℤ) (y : ι → R) :=
  Grid.value Λ f (Int.castRingHom R) y

theorem value_map (f : Coeff ι ℤ) (y : ι → R) (φ : R →+* S) :
    φ (integralValue Λ f y) = integralValue Λ f (φ ∘ y) := by
  simp [integralValue, Grid.value, map_sum, map_prod]

def universal (K : ℕ) (i : ι) : Polynomial (MvPolynomial (Slots ι K) ℤ) :=
  paths MvPolynomial.X i

omit [Fintype ι] in
theorem universal_map (z : Slots ι K → R) (i : ι) :
    (universal K i).map (subst z) = paths z i := by
  rw [universal, map_paths, show subst z ∘ MvPolynomial.X = z from
    funext (subst_X z)]

theorem equation_coeff (f : Coeff ι ℤ) (z : Slots ι K → R) (k : ℕ) :
    subst z ((integralValue Λ f (universal K)).coeff k) =
      (integralValue Λ f (paths z)).coeff k := by
  rw [← coeff_map]
  have he : mapRingHom (subst z) ∘ universal K = paths z := funext (universal_map z)
  exact congrArg (fun g : Polynomial R => g.coeff k)
    ((value_map (Λ := Λ) f (universal K) (mapRingHom (subst z))).trans (by rw [he]))

/-- Incidence conditions, expressed solely as integral polynomial equations. -/
def incidence (Λ : Finset (ι → ℕ)) (F : List (Coeff ι ℤ)) (K : ℕ) (x : ι → ℤ) :
    Set (MvPolynomial (Slots ι K) ℤ) :=
  Set.range (fun i => (universal K i).coeff 0 - MvPolynomial.C (x i)) ∪
  {g | ∃ f ∈ F, ∃ k, g = (integralValue Λ f (universal K)).coeff k}

def Through (Λ : Finset (ι → ℕ)) (F : List (Coeff ι ℤ)) (x : ι → ℤ)
    (u : ι → Polynomial R) : Prop :=
  (∀ i, (u i).eval 0 = (x i : R)) ∧ (∀ f ∈ F, integralValue Λ f u = 0)

theorem incidence_iff (z : Slots ι K → R) :
    (∀ g ∈ incidence Λ F K x, subst z g = 0) ↔ Through Λ F x (paths z) := by
  have hf (i : ι) : subst z ((universal K i).coeff 0 - MvPolynomial.C (x i)) =
      (paths z i).eval 0 - (x i : R) := by
    rw [map_sub, subst_C, ← coeff_map, universal_map, coeff_zero_eq_eval_zero]
  constructor
  · intro h
    constructor
    · intro i
      rw [← sub_eq_zero, ← hf]
      exact h _ (Or.inl (Set.mem_range_self i))
    · intro f hF
      ext k
      rw [coeff_zero, ← equation_coeff]
      exact h _ (Or.inr ⟨f, hF, k, rfl⟩)
  · intro h g hg
    rcases hg with ⟨i, rfl⟩ | ⟨f, hF, k, rfl⟩
    · rw [hf, h.1, sub_self]
    · rw [equation_coeff, h.2 f hF, coeff_zero]

/-- Geometric rigidity in characteristic zero at the indicated cutoff. -/
def Geometric (Λ : Finset (ι → ℕ)) (F : List (Coeff ι ℤ)) (K : ℕ) (x : ι → ℤ) : Prop :=
  ∀ u : ι → Polynomial (AlgebraicClosure ℚ), (∀ i, (u i).natDegree ≤ K) →
    Through Λ F x u → ∀ i, (u i).natDegree = 0

theorem specialize_path (h : Geometric Λ F K x) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ (L : Type) [Field L] [CharP L p],
    ∀ u : ι → Polynomial L, (∀ i, (u i).natDegree ≤ K) →
    Through Λ F x u → ∀ i, (u i).natDegree = 0 := by
  have hh (i : ι) (k : Fin K) (z : Slots ι K → AlgebraicClosure ℚ)
      (hz : ∀ g ∈ incidence Λ F K x, subst z g = 0) :
      subst z (MvPolynomial.X (i,k.succ)) = 0 := by
    rw [subst_X]
    exact (paths_constant z i).mp (h _ (paths_degree z) ((incidence_iff z).mp hz) i) k
  choose B hB using fun i k => Specialization.transfer.{_,0} (hh i k)
  refine ⟨univ.sup (fun i => univ.sup (B i)), ?_⟩
  intro p hp L field char u hu hx i
  let z (s : Slots ι K) := (u s.1).coeff s.2.val
  have he : paths z = u := paths_surjective _ hu
  rw [← he] at hx ⊢
  rw [paths_constant]
  intro k
  have hlt := ((le_sup (f := B i) (mem_univ k)).trans
    (le_sup (f := fun i => univ.sup (B i)) (mem_univ i))).trans_lt hp
  simpa only [subst_X] using hB i k p hlt L z ((incidence_iff z).mpr hx)

end BoxMoments.Path
