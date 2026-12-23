module

public import BoxMoments.Divisors.Coordinates

/-!
# Normal and tangential logarithmic derivatives

The normal derivative acts by multiplication by the index of every
coefficient. A tangential derivative acts on the coefficient field.
Both preserve all powers of the uniformizer.
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing

namespace BoxMoments.Divisors

attribute [local instance 2000] Ring.toIntAlgebra

variable {S : Type*} [CommRing S]

def diff (D : Derivation ℤ S S) : Derivation ℤ S[X] S[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] theorem diff_coeff (D : Derivation ℤ S S) (P : S[X]) (i : ℕ) :
    (diff D P).coeff i = D (P.coeff i) := rfl

@[simp] theorem diff_X (D : Derivation ℤ S S) : diff D X = 0 := by
  ext i
  simp [coeff_X,apply_ite D]

def euler (S : Type*) [CommRing S] : Derivation ℤ S[X] S[X] :=
  (X : S[X]) • Derivation.restrictScalars ℤ (derivative' : Derivation S S[X] S[X])

theorem euler_apply (P : S[X]) : euler S P = X * derivative P := rfl

@[simp] theorem euler_X : euler S X = X := by rw [euler_apply,derivative_X,mul_one]

theorem keep_power {x : S} {D : Derivation ℤ S S} (h : x ∣ D x) (n : ℕ) :
    x^n ∣ D (x^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm x]
    exact dvd_add (mul_dvd_mul_left _ h) (mul_dvd_mul_right ih x)

theorem keep_multiple {x y : S} {D : Derivation ℤ S S} (h : x ∣ D x)
    (n : ℕ) (hy : x^n ∣ y) : x^n ∣ D y := by
  obtain ⟨z,rfl⟩ := hy
  rw [D.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (keep_power h _) _)

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra ℚ R] {π : R} {N : ℕ} {σ : ResidueField R →+* Jet π N}

theorem descend (hπ : Irreducible π) (hn : 0 < N)
    (hσ : ∀ x, reduction hπ hn (σ x) = x)
    (D : Derivation ℤ (ResidueField R)[X] (ResidueField R)[X]) (hd : X ∣ D X) :
    ∃ E : Derivation ℤ (Jet π N) (Jet π N), ∀ P, E (chart π σ P) = chart π σ (D P) := by
  have hk (P) (hp : chart π σ P = 0) : chart π σ (D P) = 0 :=
    (chart_ker hπ hn hσ _).mpr (keep_multiple hd N ((chart_ker hπ hn hσ _).mp hp))
  have hs := chart_surj hπ hn hσ
  exact ⟨Derivation.liftOfSurjective hs hk,Derivation.liftOfSurjective_apply hs hk⟩

theorem normal_direction (hπ : Irreducible π) (hn : 0 < N) :
    ∃ D : Derivation ℤ (Jet π N) (Jet π N), D (cut π N π) = cut π N π ∧
      ∀ y, reduction hπ hn (D y) = 0 := by
  obtain ⟨σ,hσ⟩ := section_exists hπ hn
  obtain ⟨D,hd⟩ := descend hπ hn hσ (euler _) (by simp)
  refine ⟨D,by simpa using hd X,?_⟩
  intro y
  obtain ⟨P,rfl⟩ := chart_surj hπ hn hσ y
  rw [hd,chart_residue hπ hn hσ,euler_apply,coeff_X_mul_zero]

theorem tangent_jet (hπ : Irreducible π) (hn : 0 < N)
    (δ : Derivation ℤ (ResidueField R) (ResidueField R)) :
    ∃ D : Derivation ℤ (Jet π N) (Jet π N), D (cut π N π) = 0 ∧
      ∀ y, reduction hπ hn (D y) = δ (reduction hπ hn y) := by
  obtain ⟨σ,hσ⟩ := section_exists hπ hn
  obtain ⟨D,hd⟩ := descend hπ hn hσ (diff δ) (by simp)
  refine ⟨D,by simpa using hd X,?_⟩
  intro y
  obtain ⟨P,rfl⟩ := chart_surj hπ hn hσ y
  rw [hd,chart_residue hπ hn hσ,chart_residue hπ hn hσ]
  rfl

end BoxMoments.Divisors
