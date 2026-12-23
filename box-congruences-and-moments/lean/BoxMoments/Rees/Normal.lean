module

public import BoxMoments.Rees.Local

/-!
# From the height-one tests to a single equation

The exceptional factors need only be collected at the finitely many
height-one primes over uv. Normalization and integral descent keep
the resulting polynomial independent of any later specialization.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Rees

open Divisors Pairing.Local.Ratio

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
  {m n b c d : ℕ} {F G : R[X]} {x y u v w : R}

attribute [local instance] support_prime

theorem Scaled.normal [IsNoetherianRing R] [IsIntegrallyClosed R]
    (h : Scaled m n b c F G x y u v w)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (ht : u*v ≠ 0) :
    ∃ s, ∀ P, Covers s P → u*v ∣ target m n F G x y P := by
  have := finite_support (u*v)
  let φ (p : Support (u*v)) := algebraMap R (Localization.AtPrime p.val)
  have hφ (p : Support (u*v)) :
      ∃ s, ∀ P, Covers s P → φ p (u*v) ∣ φ p (target m n F G x y P) := by
    have hi : Function.Injective (φ p) :=
      IsLocalization.injective _ p.val.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing (Localization.AtPrime p.val) := support_dvr ht p
    have ht' := (map_ne_zero_iff _ hi).mpr ht
    rw [_root_.map_mul] at ht'
    simp only [_root_.map_mul,target_map]
    exact (h.map (φ p)).at_place hd hb hc ht'
  obtain ⟨s,hs⟩ := finite_union
    (fun p P => φ p (u*v) ∣ φ p (target m n F G x y P)) hφ
  exact ⟨s,fun P hp => test (hs P hp)⟩

theorem Scaled.monic [Algebra.FiniteType ℚ R] (h : Scaled m n b c F G x y u v w)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (ht : u*v ≠ 0) :
    ∃ (P : ℤ[X]) (Δ : ℕ), P.coeff 0 ≠ 0 ∧ 0 < Δ ∧ Bezout P Δ ∧
      ∃ N : ℕ, 0 < N ∧ ∃ a : ℕ → R, Equation (target m n F G x y P) (u*v) N a := by
  have := normal_closed R
  have := normal_noetherian R
  have ht' := (map_ne_zero_iff _ (into_normal R)).mpr ht
  rw [_root_.map_mul] at ht'
  obtain ⟨s,hs⟩ := (h.map (algebraMap R (Normal R))).normal hd hb hc ht'
  obtain ⟨P,Δ,hP,h0,hΔ,he⟩ := common_polynomial s
  refine ⟨P,Δ,h0,hΔ,he,monic_division ?_⟩
  rw [_root_.map_mul,target_map]
  exact hs P hP

end BoxMoments.Rees
