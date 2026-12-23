module

public import BoxMoments.Divisors.Truncation

/-!
# Polynomial coordinates on a finite jet

A coefficient section and the image of a uniformizer generate the quotient.
The only relation is the indicated power of the variable.
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing

namespace BoxMoments.Divisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {π : R} {N : ℕ} {σ : ResidueField R →+* Jet π N}

def chart (π : R) (σ : ResidueField R →+* Jet π N) :
    (ResidueField R)[X] →ₐ[ℤ] Jet π N :=
  (eval₂RingHom σ (cut π N π)).toIntAlgHom

@[simp] theorem chart_C (x : ResidueField R) : chart π σ (C x) = σ x :=
  eval₂_C _ _

@[simp] theorem chart_X : chart π σ X = cut π N π := eval₂_X _ _

variable [Algebra ℚ R]

theorem chart_residue (hπ : Irreducible π) (hn : 0 < N)
    (hσ : ∀ x, reduction hπ hn (σ x) = x) (P : (ResidueField R)[X]) :
    reduction hπ hn (chart π σ P) = P.coeff 0 := by
  have he : (reduction hπ hn).toRingHom.comp (chart π σ).toRingHom = constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro x
      change reduction hπ hn (chart π σ (C x)) = _
      simp [hσ]
    · change reduction hπ hn (chart π σ X) = _
      simp [residue_zero hπ]
  exact DFunLike.congr_fun he P

theorem chart_surj (hπ : Irreducible π) (hn : 0 < N)
    (hσ : ∀ x, reduction hπ hn (σ x) = x) : Function.Surjective (chart π σ) := by
  have hd (m : ℕ) (x : Jet π N) :
      ∃ P, (cut π N π)^m ∣ x - chart π σ P := by
    induction m generalizing x with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      let y := reduction hπ hn x
      have hz : x - σ y ∈ RingHom.ker (reduction hπ hn).toRingHom := by
        change reduction hπ hn (x-σ y) = 0
        rw [map_sub,hσ,sub_self]
      rw [reduction_ker,Ideal.mem_span_singleton] at hz
      obtain ⟨z,hz⟩ := hz
      obtain ⟨P,c,hc⟩ := ih z
      refine ⟨C y + X*P,c,?_⟩
      rw [map_add,chart_C,map_mul,chart_X,← sub_sub,hz,← mul_sub,hc,pow_succ',mul_assoc]
  intro x
  obtain ⟨P,hp⟩ := hd N x
  rw [cut_power,zero_dvd_iff,sub_eq_zero] at hp
  exact ⟨P,hp.symm⟩

theorem last_digit (hπ : Irreducible π) (hn : 0 < N) {x : Jet π N}
    (h : cut π N π ^ (N-1) * x = 0) : reduction hπ hn x = 0 := by
  obtain ⟨z,rfl⟩ := cut_surj π N x
  rw [← map_pow,← map_mul,cut_zero] at h
  rw [show π^N = π^(N-1)*π by rw [← pow_succ,Nat.sub_add_cancel hn]] at h
  rw [reduction_cut,residue_zero hπ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp h

theorem chart_ker (hπ : Irreducible π) (hn : 0 < N)
    (hσ : ∀ x, reduction hπ hn (σ x) = x) (P : (ResidueField R)[X]) :
    chart π σ P = 0 ↔ X^N ∣ P := by
  have hd (m : ℕ) (hm : m ≤ N) (Q : (ResidueField R)[X])
      (hq : cut π N π ^ (N-m) * chart π σ Q = 0) : X^m ∣ Q := by
    induction m generalizing Q with
    | zero => simp
    | succ m ih =>
      have ht : Q.coeff 0 = 0 := by
        rw [← chart_residue hπ hn hσ]
        apply last_digit
        rw [show N-1 = m + (N-(m+1)) by omega,pow_add,mul_assoc,hq,mul_zero]
      obtain ⟨Z,rfl⟩ := X_dvd_iff.mpr ht
      rw [map_mul,chart_X,← mul_assoc,← pow_succ,show N-(m+1)+1 = N-m by omega] at hq
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih (by omega) Z hq)
  refine ⟨fun hp => hd N le_rfl P (by simp [hp]),?_⟩
  rintro ⟨Z,rfl⟩
  rw [map_mul,map_pow,chart_X,cut_power,zero_mul]

end BoxMoments.Divisors
