module

public import BoxMoments.Relative.Polarization

/-!
# Forming a list of metrized divisor classes

All comparisons for the three applications will be constructed by
rational linear operations on integral divisors. A single section rule
for one arbitrary rational class suffices for all combinations.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Relative

open Geometry Sections LocalHeights

variable {Ω I : Type*} {Y : FixedPair} {u : Ω → Y.datum.Point}
  {B : Polarization (Y := Y) u} {pairs : FixedPair → Prop}

structure System (B : Polarization (Y := Y) u) (I : Type*) where
  cls : I → Sections.Space B.dim
  metric : I → Ω → Frame
  good : ∀ i, B.Good (cls i) (metric i)

namespace System

variable (D : System B I)

def classes : Classes I where
  dim := B.dim
  list := D.cls
  effective := B.effective
  covering := B.covering
  duality := B.duality
  density := B.density

def global (i : I) := (D.good i).choose

theorem agrees (i : I) (z : Ω) : D.global i (u z) = D.metric i z :=
  (D.good i).choose_spec.2 _

def model [Finite I] (h : pairs Y) : Sections.Model (FixedPair.dataOf pairs) I where
  Y := Y.datum
  allowed := ⟨Y,h,rfl⟩
  classes := D.classes
  A := B.A
  ample := B.ample
  metricA := B.metricA
  metric y i := D.global i y
  ample_eq := B.reads
  sections s v η hη hv := by
    have he (i) := B.power (D.good i).choose_spec.1 (v i)
    have ht := B.big (B.global_sum s _ _ he) η hη hv
    obtain ⟨b⟩ := ht
    have eq : (fun y => (∑ i ∈ s, (v i : ℝ) • D.global i) y + (η:ℝ) • B.metricA y) =
        Sections.tensor (Y := Y.datum) B.metricA (fun y i => D.global i y) s v η := by
      funext y
      rw [Sections.tensor,Finset.sum_apply]
      rfl
    rw [← eq]
    exact ⟨b⟩

end System

def zeroRatio {f : Ω → ℝ} (h : ∀ x, f x = 0) : Sections.Ratio f where
  X := Unit
  K := {()}
  compact := isCompact_singleton
  value _ := 1
  continuous := continuousOn_const
  positive _ _ := one_pos
  extendsLog x := ⟨(),rfl,by rw [h,Real.log_one]⟩

def same {f g : Ω → Frame} (h : ∀ x, f x = g x) : Equivalent f g where
  scalar _ := 1
  unit _ := one_ne_zero
  comparison := by
    have he : principal 1 = 0 := by simp [principal]
    simp only [he,add_zero]
    exact {
      archimedean := zeroRatio (fun z => by rw [h,sub_self])
      bad := ∅
      ratios := fun _ _ => zeroRatio (fun z => by rw [h,sub_self])
      good := fun _ _ z => by rw [h] }

end BoxMoments.Relative
