module

public import BoxMoments.Sections.Comparison
public import BoxMoments.Sections.Descent
public import BoxMoments.Sections.Interior

/-!
# The height inequality supplied by one rational section

The local data concern a positive tensor power. The comparison uses
the generator of that power, changed by the rational scalar relating
it to the nonzero section. The zero set is excluded once.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Sections

open Geometry Metrics

variable {Y : Datum}

structure Realization (Y : Datum) (F : Y.Point → Frame) where
  locus : Set Y.Point
  dense : locus ∈ Y.generic
  power : ℕ
  pos : 0 < power
  scalar : locus → ℚ
  unit : ∀ x, scalar x ≠ 0
  norm : ℕ → locus → ℝ
  sectionNorm : Effective norm
  comparison : Comparison (ofEffective sectionNorm)
    (fun x => (power:ℝ) • F x.val + principal (scalar x))

theorem Realization.lower {F : Y.Point → Frame} (h : Realization Y F) :
    ∃ C : ℝ, ∀ᶠ x in Y.generic, -C ≤ total (F x) := by
  obtain ⟨A,_,ha⟩ := lower_effective h.sectionNorm
  obtain ⟨B,_,hb⟩ := h.comparison.bounded
  refine ⟨(A+B)/h.power,?_⟩
  filter_upwards [h.dense] with x hx
  let z : h.locus := ⟨x,hx⟩
  have he := (abs_le.mp (hb z)).2
  rw [map_add,product_formula (h.unit z),add_zero,map_smul,smul_eq_mul] at he
  have hp : (0:ℝ) < h.power := Nat.cast_pos.mpr h.pos
  rw [← neg_div,div_le_iff₀ hp]
  change _ ≤ total (F z.val) * h.power
  linarith [ha z]

structure Bundle (Y : Datum) (F : Y.Point → Frame) where
  gluing : Glue
  complexSection : gluing.HasSection
  metric : gluing.Rational → Realization Y F

theorem Bundle.lower {F : Y.Point → Frame} (b : Bundle Y F) :
    ∃ C : ℝ, ∀ᶠ x in Y.generic, -C ≤ total (F x) := by
  obtain ⟨s⟩ := b.gluing.rational b.complexSection
  exact (b.metric s).lower

variable {I : Type*}

def tensor (A : Y.Point → Frame) (H : Y.Point → I → Frame)
    (s : Finset I) (v : I → ℚ) (η : ℚ) (x : Y.Point) : Frame :=
  (∑ i ∈ s, cast v i • H x i) + (η:ℝ) • A x

theorem tensor_height (A : Y.Point → Frame) (H : Y.Point → I → Frame)
    (s : Finset I) (v : I → ℚ) (η : ℚ) (x : Y.Point) :
    total (tensor (Y := Y) A H s v η x) =
      (∑ i ∈ s, cast v i * total (H x i)) + (η:ℝ) * total (A x) := by
  simp only [tensor,map_add,map_sum,map_smul,smul_eq_mul]

end BoxMoments.Sections
