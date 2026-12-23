module

public import BoxMoments.Divisors.Associated
public import BoxMoments.Divisors.Exceptions
public import BoxMoments.Divisors.Normalization

/-!
# Uniform divisibility on a normal coefficient space
-/

@[expose] public section

noncomputable section

open Polynomial Finset IsLocalRing

namespace BoxMoments.Divisors

theorem finite_union {ι : Type*} [Finite ι] (T : ι → ℤ[X] → Prop)
    (h : ∀ i, ∃ s, ∀ P, Covers s P → T i P) :
    ∃ s, ∀ P, Covers s P → ∀ i, T i P := by
  classical
  let := Fintype.ofFinite ι
  choose s hs using h
  refine ⟨univ.biUnion s,fun P hp i => hs i P ?_⟩
  intro f hf
  exact hp f (mem_biUnion.mpr ⟨i,mem_univ _,hf⟩)

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
  {m n b c d : ℕ} {x u v : R} {F G : R[X]}

def value (m n : ℕ) (F G : R[X]) (x : R) (P : ℤ[X]) :=
  F.coeff m * G.coeff n * (P.map (Int.castRingHom R)).eval x

omit [IsDomain R] [Algebra ℚ R] in
theorem value_map {S : Type*} [CommRing S] (f : R →+* S) (m n : ℕ)
    (F G : R[X]) (x : R) (P : ℤ[X]) :
    f (value m n F G x P) = value m n (F.map f) (G.map f) (f x) P := by
  simp only [value,_root_.map_mul,coeff_map,int_eval_map]

theorem Data.at_place [IsDiscreteValuationRing R] (h : Data m n b c F G x u v)
    (hd : 0 < d) (hb : d*b = n) (hc : d*c = m) (hx : x ≠ 0) (ht : u*v ≠ 0) :
    ∃ s, ∀ P, Covers s P → u*v ∣ value m n F G x P := by
  by_cases hs : u*v ∣ F.coeff m * G.coeff n
  · exact ⟨∅,fun _ _ => dvd_mul_of_dvd_left hs _⟩
  obtain ⟨hunit,halg,hp⟩ := h.local_result hd hb hc hx ht hs
  obtain ⟨f,hf⟩ := factor_of_residue halg ((residue_ne_zero_iff_isUnit _).mpr hunit)
  exact ⟨{f},fun P he => hp P (hf P (he f (mem_singleton_self _)))⟩

attribute [local instance] support_prime

theorem Data.normal [IsNoetherianRing R] [IsIntegrallyClosed R]
    (h : Data m n b c F G x u v) (hd : 0 < d) (hb : d*b = n) (hc : d*c = m)
    (hx : x ≠ 0) (ht : u*v ≠ 0) : ∃ s, ∀ P, Covers s P → u*v ∣ value m n F G x P := by
  have := finite_support (u*v)
  let f (p : Support (u*v)) := algebraMap R (Localization.AtPrime p.val)
  have he (p : Support (u*v)) :
      ∃ s, ∀ P, Covers s P → f p (u*v) ∣ f p (value m n F G x P) := by
    have hi : Function.Injective (f p) :=
      IsLocalization.injective _ p.val.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing (Localization.AtPrime p.val) := support_dvr ht p
    have ht' := (map_ne_zero_iff _ hi).mpr ht
    rw [_root_.map_mul] at ht'
    simp only [_root_.map_mul,value_map]
    exact (h.map (f p)).at_place hd hb hc ((map_ne_zero_iff _ hi).mpr hx) ht'
  obtain ⟨s,hs⟩ := finite_union
    (fun p P => f p (u*v) ∣ f p (value m n F G x P)) he
  exact ⟨s,fun P hp => test (hs P hp)⟩

theorem Data.on_normalization [Algebra.FiniteType ℚ R]
    (h : Data m n b c F G x u v) (hd : 0 < d) (hb : d*b = n) (hc : d*c = m)
    (hx : x ≠ 0) (ht : u*v ≠ 0) : ∃ s, ∀ P, Covers s P →
      algebraMap R (Normal R) (u*v) ∣ algebraMap R (Normal R) (value m n F G x P) := by
  have := normal_closed R
  have := normal_noetherian R
  have ht' := (map_ne_zero_iff _ (into_normal R)).mpr ht
  rw [_root_.map_mul] at ht'
  simp only [_root_.map_mul,value_map]
  exact (h.map (algebraMap R (Normal R))).normal hd hb hc
    ((map_ne_zero_iff _ (into_normal R)).mpr hx) ht'

end BoxMoments.Divisors
