module

public import BoxMoments.Asymptotic.Clearing
public import BoxMoments.Asymptotic.Generic
public import BoxMoments.Curves.Specialize

/-!
# Polynomial identities on almost all fibres

All polynomial degrees here are ordinary natural numbers. A polynomial
whose coefficients are sequences is zero after passage to the limit
exactly when it is zero on almost all fibres.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BoxMoments.Curves

namespace BoxMoments.Asymptotic

section Uniform

variable {R : Type*} [CommRing R] {D : ℕ}

theorem stack (f : ℕ → R[X]) (h : ∀ i, (f i).natDegree ≤ D) :
    ∃ P : (ℕ → R)[X], ∀ i : ℕ, P.map (Pi.evalRingHom _ i) = f i := by
  refine ⟨∑ j ∈ range (D+1), C (fun i => (f i).coeff j) * X^j,fun i => ?_⟩
  ext n
  rw [coeff_map,finsetSum_coeff]
  by_cases hn : n ≤ D
  · rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]; rfl
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
  · rw [coeff_eq_zero_of_natDegree_lt ((h i).trans_lt (lt_of_not_ge hn))]
    have he : (∑ j ∈ range (D+1),
        (C (fun i => (f i).coeff j) * X^j).coeff n) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [he,_root_.map_zero]

variable {T A : Type*} [CommRing T] [CommRing A] {φ : R →+* A} {ψ : ℕ → R →+* T}

theorem zero_coefficients (h : ∀ a : R, φ a = 0 ↔ ∀ᶠ i in U, ψ i a = 0)
    (P : R[X]) : P.map φ = 0 ↔ ∀ᶠ i in U, P.map (ψ i) = 0 := by
  constructor
  · intro he
    have hc : ∀ᶠ i in U, ∀ n ∈ P.support, ψ i (P.coeff n) = 0 := by
      rw [eventually_all_finset]
      intro n _
      exact (h _).mp (by rw [← coeff_map,he,coeff_zero])
    filter_upwards [hc] with i hi
    ext n
    rw [coeff_map,coeff_zero]
    by_cases hn : n ∈ P.support
    · exact hi n hn
    rw [notMem_support_iff.mp hn,_root_.map_zero]
  · intro he
    ext n
    rw [coeff_map,coeff_zero]
    apply (h _).mpr
    filter_upwards [he] with i hi
    rw [← coeff_map,hi,coeff_zero]

end Uniform

abbrev atIndex (i : ℕ) : (ℕ → Geo) →+* Geo := Pi.evalRingHom _ i

theorem poly_zero (P : (ℕ → Geo)[X]) :
    P.map takeLimit = 0 ↔ ∀ᶠ i in U, P.map (atIndex i) = 0 :=
  zero_coefficients (ψ := atIndex) (fun _ => limit_zero) P

theorem poly_pos {P : (ℕ → Geo)[X]}
    (h : ∀ᶠ i in U, 0 < (P.map (atIndex i)).natDegree) :
    0 < (P.map takeLimit).natDegree := by
  apply Nat.pos_of_ne_zero
  intro he
  have hm : (P - C (P.coeff 0)).map takeLimit = 0 := by
    rw [Polynomial.map_sub,map_C,← coeff_map,sub_eq_zero]
    exact eq_C_of_natDegree_eq_zero he
  obtain ⟨i,hi,hp⟩ := (h.and ((poly_zero _).mp hm)).exists
  rw [Polynomial.map_sub,map_C,sub_eq_zero] at hp
  rw [hp,natDegree_C] at hi
  exact lt_irrefl _ hi

theorem bi_zero (P : (ℕ → Geo)[X][X]) :
    changeBase takeLimit P = 0 ↔ ∀ᶠ i in U, changeBase (atIndex i) P = 0 :=
  zero_coefficients (φ := mapRingHom takeLimit) (ψ := fun i => mapRingHom (atIndex i)) poly_zero P

theorem moving_limit {D : ℕ} (P : (ℕ → Geo)[X][X])
    (h : ∀ᶠ i in U, ∃ u v : Geo[X], 0 < u.natDegree ∧ u.natDegree ≤ D ∧
      v.natDegree ≤ D ∧ aevalAeval u v (changeBase (atIndex i) P) = 0) :
    ∃ u v : Ambient[X], 0 < u.natDegree ∧ aevalAeval u v (changeBase takeLimit P) = 0 := by
  let T := {w : Geo[X] × Geo[X] // w.1.natDegree ≤ D ∧ w.2.natDegree ≤ D}
  have : Nonempty T := ⟨⟨(0,0),by simp⟩⟩
  have hw : ∀ᶠ i in U, ∃ w : T, 0 < w.val.1.natDegree ∧
      aevalAeval w.val.1 w.val.2 (changeBase (atIndex i) P) = 0 := by
    filter_upwards [h] with i hi
    obtain ⟨u,v,hu,hd,hv,he⟩ := hi
    exact ⟨⟨(u,v),hd,hv⟩,hu,he⟩
  obtain ⟨w,hw'⟩ := select hw
  obtain ⟨f,hf⟩ := stack (fun i => (w i).val.1) (fun i => (w i).property.1)
  obtain ⟨g,hg⟩ := stack (fun i => (w i).val.2) (fun i => (w i).property.2)
  refine ⟨f.map takeLimit,g.map takeLimit,poly_pos ?_,?_⟩
  · filter_upwards [hw'] with i hi
    unfold atIndex
    rw [hf]
    exact hi.1
  · rw [← sub_map,poly_zero]
    filter_upwards [hw'] with i hi
    rw [sub_map]
    simp only [atIndex,hf,hg]
    exact hi.2

end BoxMoments.Asymptotic
