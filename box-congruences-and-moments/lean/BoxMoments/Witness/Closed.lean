module

public import BoxMoments.Witness.Descent

/-!
# Closedness of the path condition by specialization

Given a specialization of the parameter point, localize at the
special prime and dominate its image by a valuation subring in the
generic field. Normalize the path there and pass to the residue field.
This argument also allows mixed characteristic.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace BoxMoments.Witness

variable {R L M : Type*} [CommRing R] [Field L] [Field M]

theorem specialize_at (f : R →+* L) (P : Ideal R) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ (V : ValuationSubring L) (g : R →+* V),
      V.subtype.comp g = f ∧ RingHom.ker ((residue V).comp g) = P := by
  let A := Localization.AtPrime P
  have hs (x : P.primeCompl) : IsUnit (f x.val) :=
    isUnit_iff_ne_zero.mpr fun hz => x.property (h (RingHom.mem_ker.mpr hz))
  let l : A →+* L := IsLocalization.lift hs
  obtain ⟨V,hV,hf⟩ := exists_factor_valuationRing l
  let a : A →+* V := l.codRestrict V.toSubring hV
  let g := a.comp (algebraMap R A)
  refine ⟨V,g,RingHom.ext (fun x => IsLocalization.lift_eq hs x),?_⟩
  ext x
  rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff A P x,mem_maximalIdeal,mem_maximalIdeal]
  change (¬IsUnit (a ((algebraMap R A) x))) ↔ ¬IsUnit ((algebraMap R A) x)
  have : IsLocalHom a := hf
  exact not_congr ⟨IsLocalHom.map_nonunit _,fun h => h.map a⟩

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}

theorem closed [IsAlgClosed L] [IsAlgClosed M] {f : Base Λ →+* L} {g : Base Λ →+* M}
    (hle : RingHom.ker f ≤ RingHom.ker g) (h : Admits f K) : Admits g K := by
  have := RingHom.ker_isPrime g
  obtain ⟨V,ψ,hψ,he⟩ := specialize_at f (RingHom.ker g) hle
  rw [← hψ] at h
  obtain ⟨b,hb,j,hj⟩ := h.integral
  apply normal_admits he
  exact ⟨_,hb.map (residue V),j,(congrArg (residue V) hj).trans (map_one _)⟩

/-- An algebraically closed field point with prescribed prime kernel. -/
theorem geometric (P : Ideal R) [P.IsPrime] :
    ∃ f : R →+* AlgebraicClosure (FractionRing (R ⧸ P)), RingHom.ker f = P := by
  let k := FractionRing (R ⧸ P)
  let a := algebraMap (R ⧸ P) k
  let b := algebraMap k (AlgebraicClosure k)
  refine ⟨b.comp (a.comp (Ideal.Quotient.mk P)),?_⟩
  rw [RingHom.ker_comp_of_injective _ b.injective,
    RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)]
  exact Ideal.mk_ker

end BoxMoments.Witness
