module

public import BoxMoments.LocalHeights.Parameters
public import BoxMoments.LocalHeights.Arithmetic

/-!
# Homogeneous coordinates on the inverse chart

An ample line bundle need only have a positive very ample power. The
polynomials representing its projective coordinates are fixed before
the exceptional set of the height inequality is chosen.
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Sections

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} {S : Scale} {P : Parameters S}

structure Inverse (P : Parameters S) (r : ℕ) (ι κ : Type*) where
  m : ℕ
  power : ℕ
  pos : 0 < power
  image : Fin (m+1) → MvPolynomial (P.Variables r ι κ) ℤ

namespace Inverse

variable (D : Inverse P r ι κ)

def value (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) :=
  fun j => eval (P.coordinates i x c) (D.image j)

def height (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) :=
  Metrics.projective (D.value i x c)

theorem control (b : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in U,
    ∀ (x : Fin r → ι → ℤ) (c : κ → ℤ), HasSize (S.N i) b x c →
      D.height i x c ≤ A * Real.log (S.N i) + B := by
  obtain ⟨a,ha,he⟩ := Metrics.bound D.image
  have ha' := zero_le_one.trans ha
  refine ⟨1+a*P.weight r b ι κ,le_add_of_nonneg_right
    (mul_nonneg ha' (P.weight_pos r b)),a,ha',?_⟩
  filter_upwards [P.bound r b (ι := ι) (κ := κ)] with i hi x c hx
  apply (he (P.coordinates i x c)).trans
  have hm := (show 1 ≤ (2:ℕ) by decide).trans (S.large i)
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  linarith only [mul_le_mul_of_nonneg_left (hi x c hx) ha',hl]

omit [Fintype ι] [Fintype κ] in
theorem ample {Ω : Type*} (i : Ω → ℕ) (x : Ω → Fin r → ι → ℤ) (c : Ω → κ → ℤ)
    (metric : Ω → Frame) (cmp : Equivalent (fun z => (D.power:ℝ) • metric z)
      (fun z => primitive (D.height (i z) (x z) (c z)))) :
    Bounded (fun z => Sections.total (metric z)) (fun z => D.height (i z) (x z) (c z)) := by
  obtain ⟨B,hB,h⟩ := cmp.upper
  refine ⟨B,hB,fun z => ?_⟩
  have hv := h z
  simp only [Function.comp_apply,map_smul,smul_eq_mul,total_primitive] at hv
  by_cases hz : 0 ≤ Sections.total (metric z)
  · exact (le_mul_of_one_le_left hz (Nat.one_le_cast.mpr D.pos)).trans hv
  have he : 0 ≤ D.height (i z) (x z) (c z) := Real.log_nonneg (le_max_left _ _)
  exact (not_le.mp hz).le.trans (add_nonneg he hB)

end Inverse

end BoxMoments.LocalHeights
