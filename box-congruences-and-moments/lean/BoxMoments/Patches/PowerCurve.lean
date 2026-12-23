module

public import BoxMoments.Patches.Setup

/-!
# Smoothness and box conditions for the power congruence
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Patch

def power (b c : ℕ) (u : ℤ) : Form := X 0 ^ b - C u * X 1 ^ c

def admissible (N b c U V : ℕ) (u : ℤ) (z : ℤ × ℤ) : Prop :=
  z.1.natAbs ≤ U ∧ z.2.natAbs ≤ V ∧
  IsUnit (z.1 : ZMod N) ∧ IsUnit (z.2 : ZMod N) ∧
  (z.1 : ZMod N)^b = (u : ZMod N) * (z.2 : ZMod N)^c

variable {N b c U V : ℕ} {u : ℤ} {z : ℤ × ℤ}

theorem degree_power (b c : ℕ) (u : ℤ) : (power b c u).totalDegree ≤ max b c := by
  refine (totalDegree_sub _ _).trans (max_le_max (totalDegree_X_pow _ _).le ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X_pow]

theorem unit_down {a : ℤ} {p : ℕ} (hd : p ∣ N) (hu : IsUnit (a : ZMod N)) :
    IsUnit (a : ZMod p) := by
  simpa only [map_intCast] using hu.map (ZMod.castHom hd (ZMod p))

theorem power_smooth (hbc : b.Coprime c) (hu : IsUnit (u : ZMod N))
    (hz : admissible N b c U V u z) : smooth N (power b c u) z := by
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  by_cases hpb : p ∣ b
  · have hpc : ¬p ∣ c := fun hpc =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpb,hpc⟩ hbc
    have hc : (c : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hpc
    refine ⟨1, ?_⟩
    simp only [power, map_sub, pderiv_pow, pderiv_C_mul, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, mul_one, _root_.map_neg,
      _root_.map_mul, _root_.map_natCast, _root_.map_pow, substitute_second, substitute_C,
      zero_sub, ne_eq, neg_eq_zero]
    exact mul_ne_zero (unit_down hd hu).ne_zero (mul_ne_zero hc
      (pow_ne_zero _ (unit_down hd hz.2.2.2.1).ne_zero))
  · have hb : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hpb
    refine ⟨0, ?_⟩
    simp only [power, map_sub, pderiv_pow, pderiv_C_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, mul_one,
      _root_.map_mul, _root_.map_natCast, _root_.map_pow, substitute_first, sub_zero]
    exact mul_ne_zero hb (pow_ne_zero _ (unit_down hd hz.2.2.1).ne_zero)

def powerProblem (N b c U V : ℕ) (u : ℤ) (s : Finset (ℤ × ℤ)) : Problem where
  N := N
  G := power b c u
  a := -(U : ℤ) - 1
  b := -(V : ℤ) - 1
  H := 2*U + 1
  K := 2*V + 1
  E := s
  tests := fun _ => []

theorem valid_power {s : Finset (ℤ × ℤ)} {γ : ℝ}
    (hbc : b.Coprime c) (hn : 1 < N) (hu : IsUnit (u : ZMod N))
    (hM : ((2*U+1 : ℕ) : ℝ) * (↑(2*V+1 : ℕ) : ℝ) ≤ (N : ℝ)^(1-γ))
    (hs : ∀ z ∈ s, admissible N b c U V u z) :
    (powerProblem N b c U V u s).Valid (max b c) γ := by
  refine ⟨hn, Nat.succ_pos _, Nat.succ_pos _, hM, degree_power _ _ _, by simp [powerProblem],
    ?_, ?_, fun z hz => power_smooth hbc hu (hs z hz), by simp [powerProblem]⟩
  · intro z hz
    obtain ⟨hx, hy, _⟩ := hs z hz
    simp only [powerProblem, mem_product, mem_interval]
    omega
  · intro z hz
    have he := (hs z hz).2.2.2.2
    change satisfies N (power b c u) z
    simpa only [satisfies, power, _root_.map_sub, _root_.map_mul,
      _root_.map_pow, substitute_first, substitute_second, substitute_C, sub_eq_zero] using he

theorem power_mod {P Q : Polynomial ℤ} (h : identityMod N (power b c u) P Q) :
    reduce N P ^ b = Polynomial.C (u : ZMod N) * reduce N Q ^ c := by
  simpa only [identityMod, power, _root_.map_sub, _root_.map_mul, _root_.map_pow,
    substitute_first, substitute_second, substitute_C, sub_eq_zero, Polynomial.C_eq_intCast] using h

end BoxMoments.Patch
