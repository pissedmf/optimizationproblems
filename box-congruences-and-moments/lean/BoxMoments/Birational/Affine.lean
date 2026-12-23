module

public import BoxMoments.Geometry.Fixed

/-!
# Rational sections on an affine open of a fixed pair

A nonempty open immersion into the interior gives actual sections
over Spec ℚ. An arbitrary generic condition on the pair can be
enforced by the nonvanishing of a single regular function.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BoxMoments.Birational

open Geometry

structure Affine (Y : FixedPair) (A : Type) [CommRing A] where
  constants : ℚ →+* A
  j : Spec (CommRingCat.of A) ⟶ Y.X
  [immersion : IsOpenImmersion j]
  over : j ≫ Y.π = Spec.map (CommRingCat.ofHom constants)
  interior : ∀ x, j x ∉ Y.D

attribute [instance] Affine.immersion

namespace Affine

variable {Y : FixedPair} {A : Type} [CommRing A] (U : Affine Y A)

def point (f : A →+* ℚ) : Y.datum.Point :=
  ⟨Spec.map (CommRingCat.ofHom f) ≫ U.j,by
    rw [Category.assoc,U.over,← Spec.map_comp,← CommRingCat.ofHom_comp,
      show f.comp U.constants = RingHom.id ℚ from Subsingleton.elim _ _,
      CommRingCat.ofHom_id,Spec.map_id],by
    rw [Scheme.Hom.comp_apply]
    exact U.interior _⟩

theorem in_basic (f : A →+* ℚ) {a : A} (ha : f a ≠ 0) :
    (Spec.map (CommRingCat.ofHom f)) (default : rationalBase) ∈ PrimeSpectrum.basicOpen a := by
  let p : PrimeSpectrum ℚ := (default : rationalBase)
  rw [Spec.map_apply]
  change PrimeSpectrum.comap f p ∈ PrimeSpectrum.basicOpen a
  rw [PrimeSpectrum.mem_basicOpen,PrimeSpectrum.comap_asIdeal,Ideal.mem_comap]
  change f a ∉ p.asIdeal
  rw [Ideal.eq_bot_of_prime p.asIdeal,Ideal.mem_bot]
  exact ha

variable [Nontrivial A]

theorem generic {O : Y.datum.Point → Prop} (hO : ∀ᶠ y in Y.datum.generic, O y) :
    ∃ a : A, a ≠ 0 ∧ ∀ f : A →+* ℚ, f a ≠ 0 → O (U.point f) := by
  let : IsIntegral Y.X := Y.integral
  obtain ⟨Z,hZ,hne,h⟩ := (Y.eventually_iff _).mp hO
  have hg : genericPoint Y.X ∉ Z := fun he => hne
    (Set.eq_univ_of_univ_subset ((genericPoint_spec Y.X).mem_closed_set_iff hZ |>.mp he))
  have hr : genericPoint Y.X ∈ Set.range U.j := by
    rw [(genericPoint_spec Y.X).mem_open_set_iff U.j.isOpenEmbedding.isOpen_range,
      Set.univ_inter]
    exact Set.range_nonempty _
  obtain ⟨p,hp⟩ := hr
  have ho : IsOpen (U.j ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage U.j.continuous
  have hi : p ∈ U.j ⁻¹' Zᶜ := by simpa only [Set.mem_preimage,Set.mem_compl_iff,hp] using hg
  obtain ⟨_,⟨a,rfl⟩,ha,hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open hi ho
  refine ⟨a,?_,fun f hf => h (U.point f) (hsub (in_basic f hf))⟩
  intro he
  exact (PrimeSpectrum.mem_basicOpen _ _).mp ha (he.symm ▸ Ideal.zero_mem _)

end Affine

end BoxMoments.Birational
