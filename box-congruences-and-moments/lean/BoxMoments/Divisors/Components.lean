module

public import BoxMoments.Divisors.Monic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# All rational specializations of a finite type algebra

Every evaluation factors through a minimal prime. We keep the finite
list of possible coefficients for the monic equations on all components.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Divisors

variable {R : Type*} [CommRing R] {m n b c d : ℕ} {x u v z t : R} {F G : R[X]}

abbrev Piece (R : Type*) [CommRing R] := ↥(⊥ : Ideal R).minimalPrimes

theorem piece_prime (p : Piece R) : p.val.IsPrime := p.property.1.1

def Admits (z t : R) (U : Finset R) (f : R →+* ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → R, (∀ i < n, a i ∈ U) ∧
    Equation (f z) (f t) n (fun i => f (a i))

theorem Admits.mono {U V : Finset R} {f : R →+* ℚ} (h : Admits z t U f)
    (hv : U ⊆ V) : Admits z t V f := by
  obtain ⟨n,hn,a,ha,he⟩ := h
  exact ⟨n,hn,a,fun i hi => hv (ha i hi),he⟩

theorem component_equation (I : Ideal R) {a : ℕ → R ⧸ I} (hn : 0 < n)
    (he : Equation (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I t) n a) :
    ∃ U, ∀ f : R →+* ℚ, I ≤ RingHom.ker f → Admits z t U f := by
  classical
  choose g hg using fun i => Ideal.Quotient.mk_surjective (a i)
  refine ⟨(range n).image g,?_⟩
  intro f hf
  let k := Ideal.Quotient.lift I f (fun _ hx => hf hx)
  refine ⟨n,hn,g,fun _ hi => mem_image_of_mem _ (mem_range.mpr hi),?_⟩
  have ha : a = fun i => Ideal.Quotient.mk I (g i) := funext fun i => (hg i).symm
  rw [ha] at he
  exact he.map k

variable [Algebra ℚ R] [Algebra.FiniteType ℚ R]

def Allows (I : Ideal R) (x z t : R) :=
  ∃ U, ∀ f : R →+* ℚ, I ≤ RingHom.ker f → f x ≠ 0 → f t ≠ 0 → Admits z t U f

theorem Data.component (h : Data m n b c F G x u v)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (p : Piece R) :
    ∃ s, ∀ P, Covers s P → Allows p.val x (value m n F G x P) (u*v) := by
  have := piece_prime p
  let f := Ideal.Quotient.mk p.val
  by_cases hx : f x = 0
  · refine ⟨∅,fun _ _ => ⟨∅,fun g hg he _ => False.elim (he ?_)⟩⟩
    exact hg (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  by_cases ht : f (u*v) = 0
  · refine ⟨∅,fun _ _ => ⟨∅,fun g hg _ he => False.elim (he ?_)⟩⟩
    exact hg (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  rw [_root_.map_mul] at ht
  obtain ⟨s,hs⟩ := (h.map f).on_normalization hd hb hc hx ht
  refine ⟨s,fun P hp => ?_⟩
  obtain ⟨k,hk,a,ha⟩ := monic_division (hs P hp)
  rw [← value_map,← _root_.map_mul] at ha
  obtain ⟨U,hu⟩ := component_equation p.val hk ha
  exact ⟨U,fun g hg _ _ => hu g hg⟩

theorem Data.equations (h : Data m n b c F G x u v)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) :
    ∃ (P : ℤ[X]) (Δ : ℕ) (U : Finset R), P.coeff 0 ≠ 0 ∧ 0 < Δ ∧
      Pairing.Local.Ratio.Bezout P Δ ∧ ∀ f : R →+* ℚ, f x ≠ 0 → f (u*v) ≠ 0 →
        Admits (value m n F G x P) (u*v) U f := by
  classical
  have := Algebra.FiniteType.isNoetherianRing ℚ R
  let : Fintype (Piece R) := (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥).fintype
  obtain ⟨s,hs⟩ := finite_union (fun (p : Piece R) P =>
    Allows p.val x (value m n F G x P) (u*v)) (h.component hd hb hc)
  obtain ⟨P,Δ,hp,hp0,hΔ,hb⟩ := common_polynomial s
  choose U hu using hs P hp
  refine ⟨P,Δ,univ.biUnion U,hp0,hΔ,hb,?_⟩
  intro f hx ht
  have := RingHom.ker_isPrime f
  obtain ⟨p,hpr,hpf⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ RingHom.ker f)
  let i : Piece R := ⟨p,hpr⟩
  exact (hu i f hpf hx ht).mono (fun _ hh => mem_biUnion.mpr ⟨i,mem_univ _,hh⟩)

end BoxMoments.Divisors
