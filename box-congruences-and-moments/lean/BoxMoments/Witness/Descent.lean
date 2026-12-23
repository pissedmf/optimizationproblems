module

public import BoxMoments.Witness.Paths

/-!
# Descending a normalized path to a geometric point

Two field-valued points of parameter space with the same kernel
share the fraction field of the corresponding integral quotient.
A path normalized to have a coefficient equal to one descends along
this field by a finite-type specialization.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Witness

variable {ι R M L : Type*} [Fintype ι] [CommRing R] [Field M] [Field L]
  {Λ : Finset (ι → ℕ)} {K : ℕ}

theorem to_field {P : Ideal R} [P.IsPrime] {φ : R →+* L} (h : RingHom.ker φ = P) :
    ∃ f : FractionRing (R ⧸ P) →+* L,
      f.comp ((algebraMap (R ⧸ P) _).comp (Ideal.Quotient.mk P)) = φ := by
  let g := Ideal.Quotient.lift P φ (by rw [← h]; exact fun _ ha => RingHom.mem_ker.mp ha)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hy
    rw [Ideal.Quotient.eq_zero_iff_mem,← h,RingHom.mem_ker]
    exact hy
  refine ⟨IsFractionRing.lift hg,?_⟩
  ext x
  rw [RingHom.comp_apply,RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  rfl

def Normal (φ : Base Λ →+* L) (K : ℕ) : Prop :=
  ∃ a : Path.Slots ι K → L, Solution φ a ∧ ∃ j : Index ι K, a (j.1,j.2.succ) = 1

theorem descend (k : Type*) [Field k] [Algebra k L] [Algebra k M] [IsAlgClosed M]
    (φ : Base Λ →+* k) (h : Normal ((algebraMap k L).comp φ) K) :
    Admits ((algebraMap k M).comp φ) K := by
  obtain ⟨a,ha,j,hj⟩ := h
  let A := Algebra.adjoin k (Set.range a)
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  let b := fun s => (⟨a s,Algebra.subset_adjoin (Set.mem_range_self s)⟩ : A)
  have hb : Solution ((algebraMap k A).comp φ) b := by
    apply Solution.reflect A.val.toRingHom Subtype.val_injective
    exact ha
  obtain ⟨f⟩ := Curves.point (K := k) M A
  have he : f.toRingHom.comp ((algebraMap k A).comp φ) = (algebraMap k M).comp φ :=
    RingHom.ext fun x => f.commutes (φ x)
  refine ⟨f.toRingHom ∘ b,he ▸ hb.map f.toRingHom,j,?_⟩
  have ht : b (j.1,j.2.succ) = 1 := Subtype.ext hj
  simp [ht]

theorem normal_admits [IsAlgClosed M] {φ : Base Λ →+* L} {ψ : Base Λ →+* M}
    (he : RingHom.ker φ = RingHom.ker ψ) (h : Normal φ K) : Admits ψ K := by
  have := RingHom.ker_isPrime ψ
  let P := RingHom.ker ψ
  let k := FractionRing (Base Λ ⧸ P)
  let g := (algebraMap (Base Λ ⧸ P) k).comp (Ideal.Quotient.mk P)
  obtain ⟨f,hf⟩ := to_field he
  obtain ⟨f',hf'⟩ := to_field (φ := ψ) rfl
  let := f.toAlgebra
  let := f'.toAlgebra
  change (algebraMap k L).comp g = φ at hf
  change (algebraMap k M).comp g = ψ at hf'
  rw [← hf] at h
  rw [← hf']
  exact descend k g h

end BoxMoments.Witness
