module

public import BoxMoments.LocalHeights.Chart
public import BoxMoments.LocalHeights.Boundary
public import BoxMoments.Sections.Height

/-!
# The common part of the three geometric lifts

A chart supplies actual projective coordinates and homogeneous reductions,
local frames of the exceptional ideal and a metrized effective remainder
for the log discrepancy. None of its fields is an asymptotic height sign.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections

variable {ι κ L I : Type*} [Fintype κ] [Finite I] {S : Scale} {P : Parameters S}
    {r : ℕ} {pairs : Datum → Prop}

def coefficient (d r : ℕ) : ℝ := ((d * (r-1) - 1 : ℕ) : ℝ)

theorem coefficient_ge {d : ℕ} (hd : 1 ≤ d) (hr : 3 ≤ r) :
    (r:ℝ) - 2 ≤ coefficient d r := by
  have hh : r-2 ≤ d * (r-1) - 1 := by
    have h := Nat.le_mul_of_pos_left (r-1) hd
    omega
  have h := Nat.cast_le (α := ℝ) |>.mpr hh
  rwa [Nat.cast_sub (show 2 ≤ r by omega),Nat.cast_ofNat] at h

structure Lift (V : Fibre S ι) (T : Tests ι κ L) (R : Inverse P r ι κ)
    (H : Sections.Model pairs I) (O : H.Y.Point → Prop) where
  chart : Chart V r T
  point : Site chart → H.Y.Point
  inside : ∀ z, O (point z)
  nonzero : ∀ z : Site chart, ∃ j, R.value z.i z.x z.c j ≠ 0
  ample : Equivalent (fun z => (R.power:ℝ) • H.metricA (point z))
    (fun z => primitive (R.height z.i z.x z.c))
  boundary : Boundary (fun z (a : Fin r × ι) => z.x a.1 a.2) (fun z => H.Y.count (point z))
  exceptional : Exceptional chart
  dim : ℕ
  positive : 1 ≤ dim
  before : Site chart → Frame
  after : Site chart → Frame
  canonical : ∀ z, Sections.total (after z) = H.Y.canonical (point z)
  discrepancy : Below (fun z => before z + coefficient dim r • exceptional.metric z) after

namespace Lift

variable {V : Fibre S ι} {T : Tests ι κ L} {R : Inverse P r ι κ}
    {H : Sections.Model pairs I} {O : H.Y.Point → Prop} (D : Lift V T R H O)

def base (z : Site D.chart) : Frame := poles (P.base z.i z.c)

theorem ample_bound :
    Bounded (fun z => H.Y.ample (D.point z))
      (fun z => R.height z.i z.x z.c) := by
  simpa only [H.ample_eq] using
    R.ample Site.i Site.x Site.c (fun z => H.metricA (D.point z)) D.ample

theorem canonical_bound (hr : 3 ≤ r) :
    Bounded (fun z => Sections.total (D.before z) +
      ((r:ℝ)-2) * Sections.total (D.exceptional.metric z))
      (fun z => H.Y.canonical (D.point z)) := by
  obtain ⟨B,hB,h⟩ := D.discrepancy.upper
  obtain ⟨C,hC,hc⟩ := lower_effective D.exceptional.effective
  have ht := sub_nonneg.mpr (coefficient_ge D.positive hr)
  refine ⟨B + (coefficient D.dim r - ((r:ℝ)-2)) * C,add_nonneg hB (mul_nonneg ht hC),fun z => ?_⟩
  have hh := h z
  simp only [Function.comp_apply,map_add,map_smul,smul_eq_mul,D.canonical] at hh
  have he : -C ≤ Sections.total (D.exceptional.metric z) := hc z
  linarith only [hh,mul_le_mul_of_nonneg_left he ht]

end Lift

end BoxMoments.LocalHeights
