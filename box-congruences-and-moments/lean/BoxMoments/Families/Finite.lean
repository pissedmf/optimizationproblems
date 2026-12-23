module

public import BoxMoments.Families.Relations

/-!
# A single specialization set for the whole ideal

Clear denominators for a single relation and use Noetherianity to choose
the indices on which every rational relation holds simultaneously.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace BoxMoments.Families

open Geometry LocalHeights Support Asymptotic

variable {S : Scale} {ι κ σ D : Type*} {r : ℕ} (V : Fibre S ι) (P : Parameters S)

theorem finite_test [Finite σ] (I : Ideal (MvPolynomial σ ℚ))
    (h : ℕ → D → Prop) (f : ℕ → D → MvPolynomial σ ℚ →+* ℚ)
    (hf : ∀ p ∈ I, ∀ᶠ i in U, ∀ x, h i x → f i x p = 0) :
    ∀ᶠ i in U, ∀ x, h i x → I ≤ RingHom.ker (f i x) := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  change Ideal.span (s : Set (MvPolynomial σ ℚ)) = I at hs
  have ht : ∀ᶠ i in U, ∀ p : s, ∀ x, h i x → f i x p.val = 0 := by
    apply eventually_all.mpr
    intro p
    exact hf p.val (by rw [← hs]; exact Ideal.subset_span p.property)
  filter_upwards [ht] with i hi x hx
  rw [← hs]
  exact Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr (hi ⟨p,hp⟩ x hx)

def integerPoint (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) :=
  eval (fun k => (P.coordinates i x c k : ℚ))

theorem read_point (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ)
    (p : MvPolynomial (P.Variables r ι κ) ℤ) :
    integerPoint P i x c (Birational.rational p) = eval (P.coordinates i x c) p :=
  (map_eval (Int.castRingHom ℚ) _ _).symm

theorem specialize_one (p : MvPolynomial (P.Variables r ι κ) ℚ)
    (hp : p ∈ relations V P r κ) :
    ∀ᶠ i in U, ∀ (x : Fin r → ι → ℤ) (c : κ → ℤ), (∀ j, V.contains i (x j)) →
      integerPoint P i x c p = 0 := by
  obtain ⟨d,hd,q,hq⟩ := Birational.integral p
  have hm : Birational.rational q ∈ relations V P r κ := by
    rw [hq]
    exact Ideal.mul_mem_right _ _ hp
  have hz := transfer V (integralize P q) (fun h => (integral_test V P q).mpr h hm)
  filter_upwards [hz] with i hi x c hx
  have he := read_point P i x c q
  rw [hq,_root_.map_mul,_root_.map_natCast,← specialize_integral,hi _ _ hx,Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr hd.ne')

theorem specialize_all [Finite ι] [Finite κ] (r : ℕ) :
    ∀ᶠ i in U, ∀ (x : Fin r → ι → ℤ) (c : κ → ℤ), (∀ j, V.contains i (x j)) →
      relations V P r κ ≤ RingHom.ker (integerPoint P i x c) := by
  let f (i : ℕ) (z : (Fin r → ι → ℤ) × (κ → ℤ)) := integerPoint P i z.1 z.2
  let H (i : ℕ) (z : (Fin r → ι → ℤ) × (κ → ℤ)) := ∀ j, V.contains i (z.1 j)
  have hf : ∀ p ∈ relations V P r κ, ∀ᶠ i in U, ∀ z, H i z → f i z p = 0 := by
    intro p hp
    filter_upwards [specialize_one V P (r := r) (κ := κ) p hp] with i hi z hz
    exact hi z.1 z.2 hz
  filter_upwards [finite_test (relations V P r κ) H f hf] with i hi x c hx
  exact hi (x,c) hx

end BoxMoments.Families
