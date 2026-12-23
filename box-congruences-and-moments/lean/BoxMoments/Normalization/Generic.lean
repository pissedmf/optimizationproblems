module

public import BoxMoments.Normalization.Height
public import BoxMoments.Witness.Closed

/-!
# A moving point over a polynomial parameter

The fixed section is kept over the whole parameter line. Failure
of the dimension bound gives a strictly smaller prime of the
polynomial ring. Its kernel on the original coordinates is also
strictly smaller than the point ideal.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Normalization

open Dimension

variable {k σ : Type} [Field k] {J : Type*}

abbrev Ring (σ k : Type) [Field k] := MvPolynomial σ k

def sectionMap (x : σ → k) := mapRingHom (MvPolynomial.eval x)

structure Generic (I : Ideal (Ring σ k)) (x : σ → k) where
  L : Type
  [field : Field L]
  [closed : IsAlgClosed L]
  f : Polynomial (Ring σ k) →+* L
  zero : ∀ p ∈ I, f (C p) = 0
  smaller : RingHom.ker f < RingHom.ker (sectionMap x)

attribute [instance] Generic.field Generic.closed

theorem kernel (x : σ → k) :
    RingHom.ker (MvPolynomial.eval x) = MvPolynomial.vanishingIdeal k {x} := by
  ext p
  rw [RingHom.mem_ker,MvPolynomial.mem_vanishingIdeal_iff]
  simp only [MvPolynomial.aeval_eq_eval,Set.mem_singleton_iff,forall_eq]

theorem over_parameter [Fintype J] {I : Ideal (Ring σ k)} {x : σ → k}
    {A : Type} [CommRing A] [IsNoetherianRing A] (q : Ring σ k →+* A)
    (hq : Function.Surjective q) (hz : ∀ p ∈ I, q p = 0)
    (b : A →+* k) (hb : b.comp q = MvPolynomial.eval x) (hs : Function.Surjective b)
    (g : J → Polynomial (Ring σ k)) (hg : ∀ j, sectionMap x (g j) = 0)
    (hd : (Fintype.card J : ℕ∞) < (RingHom.ker b).height) :
    ∃ G : Generic I x, ∀ j, G.f (g j) = 0 := by
  have := RingHom.ker_isMaximal_of_surjective b hs
  have := RingHom.ker_isPrime (mapRingHom b)
  have hh : (Fintype.card J : ℕ∞) < (RingHom.ker (mapRingHom b)).height := by
    rw [ker_mapRingHom,height_map_C]
    exact hd
  let φ := mapRingHom q
  have he : (mapRingHom b).comp φ = sectionMap x := by rw [mapRingHom_comp,hb]; rfl
  have he' : Ideal.comap φ (RingHom.ker (mapRingHom b)) = RingHom.ker (sectionMap x) := by
    rw [← he]
    rfl
  have ha (j) : φ (g j) ∈ RingHom.ker (mapRingHom b) := by
    change ((mapRingHom b).comp φ) (g j) = 0
    rw [he,hg]
  obtain ⟨P,hP,hl,hg'⟩ := below (φ ∘ g) ha hh
  obtain ⟨ψ,hψ⟩ := Witness.geometric P
  have hl' : RingHom.ker (ψ.comp φ) < RingHom.ker (sectionMap x) := by
    change Ideal.comap φ (RingHom.ker ψ) < _
    rw [hψ,← he']
    refine lt_of_le_not_ge (Ideal.comap_mono hl.le) fun h => hl.not_ge ?_
    exact (Ideal.comap_le_comap_iff_of_surjective φ
      (Polynomial.map_surjective q hq) _ _).mp h
  refine ⟨⟨_,ψ.comp φ,?_,hl'⟩,?_⟩
  · intro p hp
    change ψ (Polynomial.map q (C p)) = 0
    rw [map_C,hz p hp,map_zero,map_zero]
  intro j
  change φ (g j) ∈ RingHom.ker ψ
  rw [hψ]
  exact hg' j

theorem generate [Finite σ] [Fintype J] {I : Ideal (Ring σ k)} {x : σ → k}
    (hx : x ∈ MvPolynomial.zeroLocus k I)
    (g : J → Polynomial (Ring σ k)) (hg : ∀ j, sectionMap x (g j) = 0)
    (hd : (Fintype.card J : ℕ∞) < (atIdeal I x).height) :
    ∃ G : Generic I x, ∀ j, G.f (g j) = 0 := by
  let q := Ideal.Quotient.mk I
  have h₀ : I ≤ RingHom.ker (MvPolynomial.eval x) := by
    intro p hp
    rw [RingHom.mem_ker,← MvPolynomial.aeval_eq_eval]
    exact MvPolynomial.mem_zeroLocus_iff.mp hx p hp
  let b := Ideal.Quotient.lift I (MvPolynomial.eval x) h₀
  have hb : b.comp q = MvPolynomial.eval x := RingHom.ext fun p =>
    Ideal.Quotient.lift_mk (a := p) I _ h₀
  have hs : Function.Surjective b := Ideal.Quotient.lift_surjective_of_surjective I _
    fun y => ⟨MvPolynomial.C y,MvPolynomial.eval_C _⟩
  refine over_parameter q Ideal.Quotient.mk_surjective
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr hp) b hb hs g hg ?_
  rw [show RingHom.ker b = atIdeal I x by
    rw [Ideal.ker_quotient_lift _ h₀,kernel]; rfl]
  exact hd

end BoxMoments.Normalization
