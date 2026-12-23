module

public import BoxMoments.AdicTests.Scale
public import BoxMoments.Patches.Tests

/-!
# Integral polynomial representatives of local tests

Both changes of coefficients preserve the total degree bound. None
of the constants for the parametrization need depend on the new
precision or on the chosen integral representatives.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.AdicTests

open Patch

variable {p : ℕ} [Fact p.Prime]

abbrev Local (p : ℕ) [Fact p.Prime] := MvPolynomial (Fin 2) ℚ_[p]
abbrev Integral (p : ℕ) [Fact p.Prime] := MvPolynomial (Fin 2) ℤ_[p]

structure Representative (G : Local p) (B : ℝ) where
  a : ℚ_[p]
  e : ℕ
  F : Integral p
  H : Form
  scale : ∀ y : ℚ_[p], ‖y‖ ≤ B ↔ ‖a*y‖ ≤ (p:ℝ)^(-(e:ℤ))
  lifts : MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) F = C a * G
  reduces : MvPolynomial.map (Int.castRingHom (ZMod (p^e))) H =
    MvPolynomial.map (PadicInt.toZModPow e) F
  degree : H.totalDegree ≤ G.totalDegree

theorem representative (G : Local p) {B : ℝ} (hB : 0 < B) : Nonempty (Representative G B) := by
  classical
  obtain ⟨a,e,ha,he⟩ := clear (G.support.image fun m => G.coeff m) hB
  let u (m : Fin 2 →₀ ℕ) : ℤ_[p] := if h : m ∈ G.support then
    ⟨a * G.coeff m,ha _ (mem_image_of_mem _ h)⟩ else 0
  let v (m : Fin 2 →₀ ℕ) : ℤ := (PadicInt.toZModPow e (u m)).val
  let F := ∑ m ∈ G.support, monomial m (u m)
  let H := ∑ m ∈ G.support, monomial m (v m)
  refine ⟨⟨a,e,F,H,he,?_,?_,?_⟩⟩
  · unfold F
    rw [map_sum]
    conv_rhs => rw [G.as_sum,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [map_monomial,C_mul_monomial]
    have hu : u m = (⟨a * G.coeff m,ha _ (mem_image_of_mem _ hm)⟩ : ℤ_[p]) :=
      dite_eq_left hm
    rw [hu]
    rfl
  · unfold H F
    rw [map_sum,map_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [map_monomial,map_monomial]
    simp [v]
  · exact totalDegree_finsetSum_le fun m hm =>
      (totalDegree_monomial_le ..).trans (le_totalDegree hm)

end BoxMoments.AdicTests
