module

public import BoxMoments.Divisors.Local
public import BoxMoments.Ratio.Boundary
public import Mathlib.RingTheory.Localization.Integral

/-!
# One squarefree polynomial for finitely many algebraic residues
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped nonZeroDivisors

namespace BoxMoments.Divisors

abbrev Factor := {P : ℚ[X] // P.Monic ∧ Irreducible P ∧ P.coeff 0 ≠ 0}

def rational (P : ℤ[X]) := P.map (algebraMap ℤ ℚ)
def Covers (s : Finset Factor) (P : ℤ[X]) := ∀ f ∈ s, f.val ∣ rational P

theorem factor_of_residue {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (hx : IsAlgebraic ℚ x) (hn : x ≠ 0) :
    ∃ f : Factor, ∀ P : ℤ[X], f.val ∣ rational P → Kills P x := by
  have hi := hx.isIntegral
  refine ⟨⟨minpoly ℚ x,minpoly.monic hi,minpoly.irreducible hi,
    minpoly.coeff_zero_ne_zero hi hn⟩,?_⟩
  intro P hp
  have he := minpoly.dvd_iff.mp hp
  rw [rational,aeval_def,eval₂_map] at he
  rw [Kills,eval_map,RingHom.ext_int (Int.castRingHom K)
    ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))]
  exact he

theorem separable_factors (s : Finset Factor) : (∏ f ∈ s, f.val).Separable := by
  refine separable_prod' (fun f _ g _ hfg => ?_) (fun f _ => f.property.2.1.separable)
  exact f.property.2.1.coprime_iff_not_dvd.mpr fun h => hfg (Subtype.ext
    (eq_of_monic_of_associated f.property.1 g.property.1
      (associated_of_dvd_dvd h (f.property.2.1.dvd_symm g.property.2.1 h))))

theorem nonzero_factors (s : Finset Factor) : (∏ f ∈ s, f.val).coeff 0 ≠ 0 := by
  change constantCoeff (∏ f ∈ s, f.val) ≠ 0
  rw [map_prod]
  exact prod_ne_zero_iff.mpr fun f _ => f.property.2.2

theorem clear_denominators (P : ℚ[X]) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : ℤ[X], rational Q = C (n:ℚ) * P := by
  let Q := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  have hn : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have he' : rational Q = C (a:ℚ) * P := by
    rw [rational,show Q = _ from rfl,he]
    ext i
    simp
  refine ⟨a.natAbs^2,pow_pos (Int.natAbs_pos.mpr hn) _,C a * Q,?_⟩
  have hh : (a.natAbs : ℚ)^2 = (a:ℚ)^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  rw [rational,Polynomial.map_mul,map_C]
  change C (a:ℚ) * rational Q = _
  rw [he',← mul_assoc,← _root_.map_mul,Nat.cast_pow,hh,sq]

theorem clear_bezout {P : ℤ[X]} (hs : (rational P).Separable) :
    ∃ Δ : ℕ, 0 < Δ ∧ Pairing.Local.Ratio.Bezout P Δ := by
  obtain ⟨U,V,h⟩ := (separable_def _).mp hs
  obtain ⟨a,ha,F,hf⟩ := clear_denominators U
  obtain ⟨b,hb,G,hg⟩ := clear_denominators V
  refine ⟨a*b,mul_pos ha hb,C (b:ℤ)*F,C (a:ℤ)*G,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,← derivative_map,
    _root_.map_natCast (algebraMap ℤ ℚ),_root_.map_mul (algebraMap ℤ ℚ),Nat.cast_mul]
  change rational P * (C (b:ℚ)*rational F) + derivative (rational P) *
    (C (a:ℚ)*rational G) = C ((a:ℚ)*b)
  rw [hf,hg,_root_.map_mul]
  linear_combination C (a:ℚ) * C (b:ℚ) * h

theorem common_polynomial (s : Finset Factor) :
    ∃ (P : ℤ[X]) (Δ : ℕ), Covers s P ∧ P.coeff 0 ≠ 0 ∧ 0 < Δ ∧
      Pairing.Local.Ratio.Bezout P Δ := by
  obtain ⟨n,hn,P,hp⟩ := clear_denominators (∏ f ∈ s, f.val)
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu := (isUnit_iff_ne_zero.mpr hn').map (C : ℚ →+* ℚ[X])
  have hs : (rational P).Separable := by
    rw [hp]
    refine ((separable_C _).mpr (isUnit_iff_ne_zero.mpr hn')).mul (separable_factors s) ?_
    obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu
    exact ⟨z,0,by rw [zero_mul,add_zero,mul_comm,hz.symm]⟩
  obtain ⟨Δ,hΔ,h⟩ := clear_bezout hs
  refine ⟨P,Δ,?_,?_,hΔ,h⟩
  · intro f hf
    rw [hp]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : Factor => z.val) hf) _
  · intro he
    have hh := congrArg (fun f : ℚ[X] => f.coeff 0) hp
    simp only [rational,coeff_map,he,_root_.map_zero,coeff_C_mul] at hh
    exact (mul_ne_zero hn' (nonzero_factors s)) hh.symm

end BoxMoments.Divisors
