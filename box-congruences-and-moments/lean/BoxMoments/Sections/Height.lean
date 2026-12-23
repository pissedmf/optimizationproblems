module

public import BoxMoments.Sections.Metric
public import BoxMoments.Sections.Cone

/-!
# Deriving the lower height field from rational big divisors

The input consists of the ample class, the individual metrizations
and the finite-cover data of a section of a positive multiple for
every rational big combination. The conclusion works for arbitrary
real pseudo-effective combinations, even with negative coefficients.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Sections

open Geometry

variable {I : Type*} {pairs : Datum → Prop}

structure Model (pairs : Datum → Prop) (I : Type*) [Finite I] where
  Y : Datum
  allowed : pairs Y
  classes : Classes I
  A : Space classes.dim
  ample : A ∈ interior (cone classes.effective)
  metricA : Y.Point → Frame
  metric : Y.Point → I → Frame
  ample_eq : ∀ x, total (metricA x) = Y.ample x
  sections : ∀ (s : Finset I) (v : I → ℚ) (η : ℚ), 0 < η →
    cast v ∈ big classes.numerical s A η → Nonempty (Bundle Y (tensor (Y := Y) metricA metric s v η))

namespace Model

variable [Finite I] (D : Model pairs I)

abbrev num : Numerical I := D.classes.numerical

def height (x : D.Y.Point) (i : I) := total (D.metric x i)

theorem rational (s : Finset I) (v : I → ℚ) (η : ℚ) (he : 0 < η)
    (hv : cast v ∈ big D.num s D.A η) :
    ∃ C : ℝ, ∀ᶠ x in D.Y.generic,
      -(η:ℝ) * D.Y.ample x - C ≤ ∑ i ∈ s, cast v i * D.height x i := by
  obtain ⟨b⟩ := D.sections s v η he hv
  obtain ⟨C,hC⟩ := b.lower
  refine ⟨C,?_⟩
  filter_upwards [hC] with x hx
  rw [tensor_height,D.ample_eq] at hx
  unfold height
  linarith

theorem real (s : Finset I) (w : I → ℝ)
    (hw : (∑ i ∈ s, w i • D.num.cls i) ∈ D.num.eff) (η : ℚ) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ x in D.Y.generic,
      -(η:ℝ) * D.Y.ample x - C ≤ ∑ i ∈ s, w i * D.height x i := by
  let : Fintype I := Fintype.ofFinite _
  exact lower_at_real s (fun x => -(η:ℝ) * D.Y.ample x) D.height
    (around D.num D.ample he hw) (fun v => D.rational s v η he)

def heights : Heights pairs I where
  Y := D.Y
  allowed := D.allowed
  num := D.num
  height := D.height
  lower s w _ _ hw := D.real s w hw

/-- The two height bounds hold at the same points of a common open. -/
theorem common (hv : Truncated pairs)
    (h : ∀ c ∈ D.classes.covering, ¬∀ i, c (D.classes.list i) < 0)
    (η : ℚ) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ x in D.Y.generic,
      D.Y.canonical x ≤ D.Y.count x + (η:ℝ) * D.Y.ample x + C ∧
      ∃ i, -(η:ℝ) * D.Y.ample x - C ≤ total (D.metric x i) := by
  refine D.heights.common hv ?_ η he
  rintro d ⟨c,hc,rfl⟩
  exact h c hc

end Model

end BoxMoments.Sections
