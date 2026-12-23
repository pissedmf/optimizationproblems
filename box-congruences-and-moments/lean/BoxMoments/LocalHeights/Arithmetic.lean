module

public import BoxMoments.Sections.Comparison
public import BoxMoments.Metrics.Size

/-!
# Metrized relations between divisor classes

An identification of rational frames allows a nonzero rational change of
generator and a change of metric. An inequality also carries an effective
remainder represented by its canonical section off the support.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Sections Geometry

variable {Ω J : Type*} {L R : Ω → Frame}

structure Equivalent (L R : Ω → Frame) where
  scalar : Ω → ℚ
  unit : ∀ z, scalar z ≠ 0
  comparison : Comparison L (fun z => R z + principal (scalar z))

structure Below (L R : Ω → Frame) where
  norm : ℕ → Ω → ℝ
  remainder : Metrics.Effective norm
  relation : Equivalent (fun z => L z + ofEffective remainder z) R

def Bounded (L R : Ω → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ z, L z ≤ R z + C

theorem uniform [Fintype J] {l r : J → Ω → ℝ} (h : ∀ j, Bounded (l j) (r j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z j, l j z ≤ r j z + C := by
  choose c hc he using h
  refine ⟨∑ j, c j,sum_nonneg fun _ _ => hc _,fun z j => ?_⟩
  exact (he j z).trans (add_le_add le_rfl (single_le_sum (f := c) (fun _ _ => hc _) (mem_univ _)))

theorem Equivalent.upper (D : Equivalent L R) : Bounded (Sections.total ∘ L) (Sections.total ∘ R) := by
  obtain ⟨C,hC,h⟩ := D.comparison.bounded
  refine ⟨C,hC,fun z => ?_⟩
  have hi := (abs_le.mp (h z)).2
  rw [map_add,product_formula (D.unit z),add_zero] at hi
  exact (sub_le_iff_le_add'.mp hi)

theorem Below.upper (D : Below L R) : Bounded (Sections.total ∘ L) (Sections.total ∘ R) := by
  obtain ⟨C,hC,h⟩ := D.relation.upper
  obtain ⟨B,hB,hb⟩ := lower_effective D.remainder
  refine ⟨C+B,add_nonneg hC hB,fun z => ?_⟩
  have hi := h z
  simp only [Function.comp_apply,map_add] at hi ⊢
  linarith only [hi,hb z]

def primitive (t : ℝ) : Frame := (t,0)

theorem total_primitive (t : ℝ) : Sections.total (primitive t) = t := by
  rw [total_formula _ ∅ (by simp [primitive]),sum_empty,add_zero]
  rfl

def pole (x : ℤ) : Frame := primitive (hInt x)

def zeroDivisor (x : ℤ) : Frame := pole x + principal (x : ℚ)

theorem total_zero {x : ℤ} (hx : x ≠ 0) : Sections.total (zeroDivisor x) = hInt x := by
  rw [zeroDivisor,pole,map_add,total_primitive,product_formula (Int.cast_ne_zero.mpr hx),add_zero]

variable [Fintype J]

def poles (x : J → ℤ) : Frame := ∑ j, pole (x j)

theorem total_poles (x : J → ℤ) : Sections.total (poles x) = Metrics.total x := by
  simp only [poles,pole,map_sum,total_primitive,Metrics.total]

def weighted (d : J → ℕ) (x : J → ℤ) := ∑ j, (d j:ℝ) • pole (x j)

theorem total_weighted (d : J → ℕ) (x : J → ℤ) :
    Sections.total (weighted d x) = ∑ j, (d j:ℝ) * hInt (x j) := by
  simp only [weighted,map_sum,map_smul,pole,total_primitive,smul_eq_mul]

end BoxMoments.LocalHeights
