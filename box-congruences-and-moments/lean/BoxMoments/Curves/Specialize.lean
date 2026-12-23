module

public import BoxMoments.Curves.Comparison
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Specializing a moving path

The field containing the path can be arbitrarily large. Adjoin its
coefficients and one inverse, and specialize at a maximal ideal.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Curves

variable {R S : Type*} [CommRing R] [CommRing S]

def changeBase (φ : R →+* S) : R[X][X] →+* S[X][X] :=
  mapRingHom (mapRingHom φ)

theorem sub_map (φ : R →+* S) (u v : R[X]) (P : R[X][X]) :
    (aevalAeval u v P).map φ = aevalAeval (u.map φ) (v.map φ) (changeBase φ P) := by
  suffices (mapRingHom φ).comp (aevalAeval (R := R) u v).toRingHom =
      (aevalAeval (R := S) (u.map φ) (v.map φ)).toRingHom.comp (changeBase φ) from
    DFunLike.congr_fun this P
  ext <;> simp [changeBase,algebraMap_eq]

theorem base_trans (K : Type*) [Field K] [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    (P : K[X][X]) :
    changeBase φ.toRingHom (changeBase (algebraMap K R) P) = changeBase (algebraMap K S) P := by
  suffices (changeBase φ.toRingHom).comp (changeBase (algebraMap K R)) =
      changeBase (algebraMap K S) from DFunLike.congr_fun this P
  ext <;> simp [changeBase]

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

theorem point (M : Type*) [Field M] [Algebra K M] [IsAlgClosed M]
    (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    Nonempty (A →ₐ[K] M) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  exact ⟨(IsAlgClosed.lift (R := K) (M := M)).comp (Ideal.Quotient.mkₐ K I)⟩

theorem lift_to_subalgebra (A : Subalgebra K L) (u : L[X])
    (h : ∀ x ∈ u.coeffs, x ∈ A) : ∃ f : A[X], f.map A.val.toRingHom = u := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro n
  exact ⟨⟨u.coeff n,by
    by_cases hn : u.coeff n = 0
    · rw [hn]; exact zero_mem _
    exact h _ (coeff_mem_coeffs hn)⟩,rfl⟩

theorem specialize (M : Type*) [Field M] [Algebra K M] [IsAlgClosed M]
    {P : K[X][X]} {u v : L[X]} (hu : 0 < u.natDegree)
    (he : aevalAeval u v (extend L P) = 0) :
    ∃ f g : M[X], 0 < f.natDegree ∧ aevalAeval f g (extend M P) = 0 := by
  classical
  let t := insert u.leadingCoeff⁻¹ (u.coeffs ∪ v.coeffs)
  let A := Algebra.adjoin K (t : Set L)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have hm (x : L) (hx : x ∈ t) : x ∈ A := Algebra.subset_adjoin hx
  obtain ⟨a,ha⟩ := lift_to_subalgebra A u (fun _ h =>
    hm _ (mem_insert_of_mem (mem_union_left _ h)))
  obtain ⟨b,hb⟩ := lift_to_subalgebra A v (fun _ h =>
    hm _ (mem_insert_of_mem (mem_union_right _ h)))
  have hi : aevalAeval a b (changeBase (algebraMap K A) P) = 0 := by
    apply Polynomial.map_injective _ (show Function.Injective A.val.toRingHom from Subtype.val_injective)
    rw [sub_map,ha,hb,base_trans K A.val,Polynomial.map_zero]
    exact he
  obtain ⟨φ⟩ := point (K := K) M A
  refine ⟨a.map φ.toRingHom,b.map φ.toRingHom,?_,?_⟩
  · have hx : IsUnit (a.coeff u.natDegree) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨u.leadingCoeff⁻¹,hm _ (mem_insert_self _ _)⟩,?_⟩
      apply (show Function.Injective A.val from Subtype.val_injective)
      rw [_root_.map_mul,_root_.map_one]
      change A.val.toRingHom _ * u.leadingCoeff⁻¹ = 1
      rw [← coeff_map,ha,coeff_natDegree,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr
        (ne_zero_of_natDegree_gt hu))]
    apply hu.trans_le
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact (hx.map φ.toRingHom).ne_zero
  · have h := congrArg (Polynomial.map φ.toRingHom) hi
    rw [sub_map,base_trans K φ,Polynomial.map_zero] at h
    exact h

end BoxMoments.Curves
