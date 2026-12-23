module

public import BoxMoments.Polynomial.Paths

/-!
# The moving coordinates of a polynomial path

At the largest possible weighted degree of a substitution, a monomial
can contribute only if it uses the full exponent in every moving
coordinate. Its coefficient is therefore the corresponding partial top
coefficient times a nonzero product of leading coefficients.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Grid

variable {ι R S : Type*} [CommRing R] [CommRing S]

theorem coeff_prod (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h _ (mem_insert_self _ _))
        ((natDegree_prod_le s f).trans (sum_le_sum hs)), ih hs]

variable [IsDomain S] [Fintype ι] [DecidableEq ι]

def moving (u : ι → Polynomial S) := univ.filter (fun i => 0 < (u i).natDegree)

def principal (d : ι → ℕ) (u : ι → Polynomial S) (i : ι) :=
  if i ∈ moving u then (u i).leadingCoeff ^ d i else 1

theorem principal_ne (d : ι → ℕ) (u : ι → Polynomial S) :
    (∏ i, principal d u i) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold principal
  split_ifs with hi
  · refine pow_ne_zero _ (leadingCoeff_ne_zero.mpr ?_)
    intro h0
    simp [moving, h0] at hi
  · exact one_ne_zero

theorem coeff_factor (d e : ι → ℕ) (u : ι → Polynomial S) (he : e ∈ rect d) (i : ι) :
    ((u i)^(e i)).coeff (d i * (u i).natDegree) =
      factor d (moving u) (fun j => (u j).eval 0) i (e i) * principal d u i := by
  rw [factor, principal]
  by_cases hm : i ∈ moving u
  · rw [ite_eq_left hm, ite_eq_left hm]
    by_cases hi : e i = d i
    · rw [ite_eq_left hi, hi, one_mul, ← natDegree_pow, coeff_natDegree, leadingCoeff_pow]
    · rw [ite_eq_right hi, zero_mul]
      exact coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_pow]
        exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (mem_rect.mp he i) hi)
          (mem_filter.mp hm).2)
  · have hz : (u i).natDegree = 0 := Nat.eq_zero_of_not_pos fun h =>
      hm (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [ite_eq_right hm, ite_eq_right hm, hz, mul_zero, mul_one, coeff_zero_eq_eval_zero, eval_pow]

theorem substituted_top (d : ι → ℕ) (c : Coeff ι R) (φ : R →+* S) (u : ι → Polynomial S) :
    (value (rect d) c (C.comp φ) u).coeff (∑ i, d i * (u i).natDegree) =
      top d (fun e => φ (c e)) (moving u) (fun i => (u i).eval 0) * ∏ i, principal d u i := by
  rw [value, finsetSum_coeff, top, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [RingHom.comp_apply, coeff_C_mul,
    coeff_prod _ (fun i => u i ^ e i) (fun i => d i * (u i).natDegree) (fun i _ =>
      natDegree_pow_le.trans (Nat.mul_le_mul_right _ (mem_rect.mp he i)))]
  simp_rw [coeff_factor d e u he]
  rw [prod_mul_distrib, mul_assoc]

theorem path_rigid (d : ι → ℕ) (c : Coeff ι R) (φ : R →+* S)
    (hφ : Function.Injective φ) (u : ι → Polynomial S) (x : ι → R)
    (hu : ∀ i, (u i).eval 0 = φ (x i))
    (he : value (rect d) c (C.comp φ) u = 0)
    (ht : ∀ J : Finset ι, J.Nonempty → top d c J x ≠ 0) :
    ∀ i, (u i).natDegree = 0 := by
  have hh := substituted_top d c φ u
  rw [he, coeff_zero, funext hu, ← top_map] at hh
  have h0 := hφ ((mul_eq_zero.mp hh.symm).resolve_right (principal_ne d u) |>.trans
    (map_zero φ).symm)
  intro i
  exact Nat.eq_zero_of_not_pos fun hi =>
    ht _ ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ h0

end BoxMoments.Grid

namespace BoxMoments.Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- At a prime every nonvanishing partial top coefficient can be used
in the path theorem. No smoothness condition is needed. -/
theorem of_top (d : ι → ℕ) (c : Coeff ι (ZMod p)) (x : ι → ℤ) (K : ℕ)
    (he : atSite d c ∅ x = 0)
    (ht : ∀ J : Finset ι, J.Nonempty → atSite d c J x ≠ 0) :
    Good (Grid.rect d) (fun _ => [c]) K x := by
  have hp : p.Prime := Fact.out
  constructor
  · intro l _ _ f hf
    obtain rfl := List.mem_singleton.mp hf
    let φ := ZMod.castHom (Nat.ordProj_dvd p l) (ZMod (l^p.factorization l))
    rw [atSite, Grid.top_empty] at he
    simpa only [Grid.value, φ, map_sum, map_prod, map_zero, map_mul, map_pow, map_intCast,
      RingHom.id_apply] using congrArg φ he
  · intro l inst hd u _ hu hf
    have hl : l = p := (Nat.prime_dvd_prime_iff_eq inst.out hp).mp hd
    subst l
    refine Grid.path_rigid d c (reduce hd) (reduce hd).injective u (fun i => (x i : ZMod p))
      ?_ (hf c (List.mem_singleton_self _)) ht
    intro i
    rw [map_intCast, hu]

end BoxMoments.Path
