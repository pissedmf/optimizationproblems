module

public import BoxMoments.Divisors.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Coefficient fields modulo a power of a uniformizer
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing

namespace BoxMoments.Divisors

abbrev Jet {R : Type*} [CommRing R] (π : R) (N : ℕ) := R ⧸ Ideal.span {π^N}

def cut {R : Type*} [CommRing R] (π : R) (N : ℕ) : R →+* Jet π N :=
  Ideal.Quotient.mk _

variable {R : Type*} [CommRing R] {π : R} {N : ℕ}

theorem cut_surj (π : R) (N : ℕ) : Function.Surjective (cut π N) :=
  Ideal.Quotient.mk_surjective

theorem cut_zero {x : R} : cut π N x = 0 ↔ π^N ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cut_power (π : R) (N : ℕ) : cut π N π ^ N = 0 := by
  rw [← map_pow,cut_zero]

theorem cut_dvd {a x : R} (ha : a ∣ π^N) : cut π N a ∣ cut π N x ↔ a ∣ x := by
  refine ⟨?_,map_dvd _⟩
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := cut_surj π N y
  rw [← map_mul,← sub_eq_zero,← map_sub,cut_zero] at hy
  exact (dvd_sub_left (dvd_mul_right a b)).mp (ha.trans hy)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem residue_zero (hπ : Irreducible π) {x : R} :
    residue R x = 0 ↔ π ∣ x := by
  rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]

variable [Algebra ℚ R]

def reduction (hπ : Irreducible π) (hn : 0 < N) :
    Jet π N →ₐ[ℚ] ResidueField R :=
  Ideal.Quotient.liftₐ _
    ({ residue R with commutes' := fun _ => rfl } : R →ₐ[ℚ] ResidueField R)
    (fun _ hx => (residue_zero hπ).mpr ((dvd_pow_self π hn.ne').trans
      (Ideal.mem_span_singleton.mp hx)))

@[simp] theorem reduction_cut (hπ : Irreducible π) (hn : 0 < N) (x : R) :
    reduction hπ hn (cut π N x) = residue R x := rfl

theorem reduction_surj (hπ : Irreducible π) (hn : 0 < N) :
    Function.Surjective (reduction hπ hn) := by
  intro x
  obtain ⟨z,rfl⟩ := residue_surjective x
  exact ⟨cut π N z,rfl⟩

theorem reduction_ker (hπ : Irreducible π) (hn : 0 < N) :
    RingHom.ker (reduction hπ hn).toRingHom = Ideal.span {cut π N π} := by
  ext x
  obtain ⟨z,rfl⟩ := cut_surj π N x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,cut_dvd (dvd_pow_self π hn.ne')]
  exact residue_zero hπ

theorem reduction_nil (hπ : Irreducible π) (hn : 0 < N) :
    IsNilpotent (RingHom.ker (reduction hπ hn).toRingHom) := by
  refine ⟨N,?_⟩
  rw [reduction_ker,Ideal.span_singleton_pow,cut_power,Ideal.span_singleton_eq_bot.mpr rfl]
  rfl

theorem section_exists (hπ : Irreducible π) (hn : 0 < N) :
    ∃ σ : ResidueField R →+* Jet π N, ∀ x, reduction hπ hn (σ x) = x := by
  have := smooth_field ℚ (ResidueField R)
  let f := AlgHom.id ℚ (ResidueField R)
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective f (reduction hπ hn)
    (reduction_surj hπ hn) (reduction_nil hπ hn)).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply f (reduction hπ hn)
      (reduction_surj hπ hn) (reduction_nil hπ hn)⟩

end BoxMoments.Divisors
