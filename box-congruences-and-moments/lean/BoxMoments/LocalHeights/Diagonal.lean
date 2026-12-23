module

public import BoxMoments.LocalHeights.Lift
public import Mathlib.Tactic.GCongr

/-!
# Summing the comparisons on the diagonal

The ample slope is fixed with the inverse. Every later change of open
affects only the additive error. That error may be enlarged to include
the finitely many errors specific to the chosen comparison list.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections

variable {ι κ L I : Type*} [Fintype κ] [Finite I] [Fintype ι] {S : Scale}
    {P : Parameters S} {r : ℕ} {pairs : Datum → Prop} {V : Fibre S ι}
    {T : Tests ι κ L} {R : Inverse P r ι κ}
    {H : Sections.Model pairs I} {O : H.Y.Point → Prop}

def Inverse.slope (R : Inverse P r ι κ) (b : ℕ) := (R.control b).choose

theorem Inverse.one_le (R : Inverse P r ι κ) (b : ℕ) : 1 ≤ R.slope b :=
  (R.control b).choose_spec.1

namespace Lift

variable (D : Lift V T R H O)

def Matches (b : ℕ) (B : ℝ) (z : Site D.chart) :=
  ∃ d : Diagonal H.Y (D.point z) r (S.N z.i) z.p P.slope (R.slope b) B
      (∑ j, hInt (z.c j)),
    d.canonical = Sections.total (D.before z) ∧ d.base = Sections.total (D.base z)

theorem diagonal (hr : 3 ≤ r) (b : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ E, B ≤ E → ∀ᶠ i in U, ∀ z : Site D.chart, z.i = i →
      HasSize (S.N i) b z.x z.c → D.Matches b E z := by
  obtain ⟨A,hA,ha⟩ := D.boundary.bound
  obtain ⟨B,hB,hb⟩ := D.exceptional.lower
  obtain ⟨C,hC,hc⟩ := D.canonical_bound hr
  obtain ⟨F,hF,hf⟩ := D.ample_bound
  obtain ⟨G,hG,hg⟩ := (R.control b).choose_spec.2
  refine ⟨A+B+C+F+G,by positivity,fun E hE => ?_⟩
  filter_upwards [hg,P.budget (κ := κ)] with i hi hp z he hz
  subst i
  have h₁ : A ≤ E := by linarith
  have h₂ : B ≤ E := by linarith
  have h₃ : C ≤ E := by linarith
  have h₄ : F+G ≤ E := by linarith
  refine ⟨⟨Sections.total (D.base z),Sections.total (D.before z),
    Sections.total (D.exceptional.metric z),(ha z).trans h₁,?_,?_,
    (hb z).trans (add_le_add le_rfl h₂),(hc z).trans (add_le_add le_rfl h₃)⟩,rfl,rfl⟩
  · have hh : R.height z.i z.x z.c ≤ R.slope b * Real.log (S.N z.i) + G := hi z.x z.c hz
    linarith only [hh,hf z,h₄]
  rw [base,total_poles]
  exact (hp z.c).trans (le_add_of_nonneg_right (hB.trans h₂))

end Lift

end BoxMoments.LocalHeights
