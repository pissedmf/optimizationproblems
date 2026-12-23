module

public import BoxMoments.Normalization.Generic
public import BoxMoments.Clustered.Equations

/-!
# The generic coordinates leave every finite fibre
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Normalization.Generic

variable {k σ : Type} [Field k] {I : Ideal (Ring σ k)} {x : σ → k} (G : Generic I x)

def t := G.f Polynomial.X

def a := G.f.comp Polynomial.C

def constants := G.a.comp C

theorem nonzero : G.t ≠ 0 := by
  intro h
  have he : Polynomial.X ∈ RingHom.ker (sectionMap x) := G.smaller.le h
  change Polynomial.map (eval x) Polynomial.X = 0 at he
  rw [Polynomial.map_X] at he
  exact Polynomial.X_ne_zero he

theorem smaller_base : RingHom.ker G.a < RingHom.ker (eval x) := by
  refine lt_of_le_not_ge ?_ fun h => G.smaller.not_ge ?_
  · intro p hp
    have he : Polynomial.C p ∈ RingHom.ker (sectionMap x) := G.smaller.le hp
    change Polynomial.map (eval x) (Polynomial.C p) = 0 at he
    rw [Polynomial.map_C,Polynomial.C_eq_zero] at he
    exact he
  rw [sectionMap,Polynomial.ker_mapRingHom]
  exact Ideal.map_le_iff_le_comap.mpr h

theorem contains : I ≤ RingHom.ker G.a := fun p hp => G.zero p hp

theorem family {J : Type*} (g : J → Ring σ k) (hg : ∀ j, G.a (g j) = 0)
    (z : σ → k) (hz : z ∈ zeroLocus k (RingHom.ker G.a)) :
    z ∈ zeroLocus k I ∧ ∀ j, eval z (g j) = 0 := by
  refine ⟨zeroLocus_anti_mono G.contains hz,fun j => ?_⟩
  rw [← aeval_eq_eval]
  exact mem_zeroLocus_iff.mp hz _ (RingHom.mem_ker.mpr (hg j))

variable [Finite σ] [IsAlgClosed k]

theorem infinite : (zeroLocus k (RingHom.ker G.a)).Infinite := by
  intro h
  have := RingHom.ker_isPrime G.a
  have he := (Dimension.maximal (RingHom.ker G.a) h).eq_of_le
    (RingHom.ker_isPrime (eval x)).ne_top G.smaller_base.le
  exact G.smaller_base.ne he

theorem holds (q : Ring σ k) (hq : ∀ z ∈ zeroLocus k (RingHom.ker G.a), eval z q = 0) :
    G.a q = 0 := by
  have hh : q ∈ vanishingIdeal k (zeroLocus k (RingHom.ker G.a)) := by
    rw [mem_vanishingIdeal_iff]
    simpa only [aeval_eq_eval] using hq
  rw [vanishingIdeal_zeroLocus_eq_radical,(RingHom.ker_isPrime G.a).isRadical.radical] at hh
  exact hh

theorem on_locus {τ : Type*} {V : Set (τ → k)} (b : τ → Ring σ k)
    (hb : ∀ z ∈ zeroLocus k (RingHom.ker G.a), eval z ∘ b ∈ V) :
    Clustered.OnLocus V G.constants (G.a ∘ b) := by
  intro Q hQ
  have he : eval₂Hom G.constants (G.a ∘ b) Q = G.a (eval₂Hom C b Q) :=
    (map_eval₂Hom C b G.a Q).symm
  rw [he]
  refine G.holds _ fun z hz => ?_
  rw [map_eval₂Hom,show (eval z).comp C = RingHom.id k from RingHom.ext fun _ => eval_C _]
  exact hQ _ (hb _ hz)

end BoxMoments.Normalization.Generic
