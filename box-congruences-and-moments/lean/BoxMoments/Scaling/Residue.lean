module

public import BoxMoments.Scaling.Exact

/-!
# The leading coefficient at a specified order
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace BoxMoments.Scaling.Scale

variable {L k : Type*} [Field L] [Field k] (D : Scale L)

abbrev Res := ResidueField D.ring

def red : D.ring →+* D.Res := residue D.ring

def inside {x : L} (h : D.high x 0) : D.ring := ⟨x,(D.integral _).mp h⟩

theorem nonnegative (x : D.ring) : D.high x 0 := (D.integral _).mpr x.property

theorem unit_iff (x : D.ring) : D.red x ≠ 0 ↔ D.Exact x 0 := by
  rw [red,Ne,residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,not_not]
  constructor
  · intro hu
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
    have he : (x : L) * y = 1 := congrArg D.ring.subtype hy |>.trans (map_one _)
    refine ⟨left_ne_zero_of_mul_eq_one he,D.nonnegative x,?_⟩
    rw [neg_zero,inv_eq_of_mul_eq_one_right he]
    exact D.nonnegative y
  intro h
  have hi := h.reciprocal
  rw [neg_zero] at hi
  apply IsUnit.of_mul_eq_one (D.inside hi)
  exact Subtype.ext (mul_inv_cancel₀ h.nz)

theorem vanishes (x : D.ring) (r : ℝ) (hr : 0 < r) (hx : D.high x r) : D.red x = 0 := by
  by_contra hn
  exact hr.not_ge (((D.unit_iff x).mp hn).bound hx)

theorem same {x y : D.ring} (h : D.red x = D.red y) (hy : D.Exact (y:L) 0) :
    D.Exact (x:L) 0 := by
  rw [← D.unit_iff,h,D.unit_iff]
  exact hy

structure Constants (D : Scale L) (f : k →+* L) : Prop where
  high : ∀ a, D.high (f a) 0

namespace Constants

variable {D} {f : k →+* L} (h : D.Constants f)

def lift (h : D.Constants f) : k →+* D.ring := f.codRestrict D.ring.toSubring fun a =>
  (D.integral _).mp (h.high a)

def reduce (h : D.Constants f) := D.red.comp h.lift

include h in
theorem exact {a : k} (ha : a ≠ 0) : D.Exact (f a) 0 := by
  refine ⟨(map_ne_zero_iff _ f.injective).mpr ha,h.high a,?_⟩
  rw [neg_zero,← map_inv₀]
  exact h.high _

end Constants

variable {D} {x : L} {r : ℝ}

theorem Exact.unit (h : D.Exact x r) {y : L} (g : D.Exact y (-r)) :
    D.Exact (x*y) 0 := by simpa only [add_neg_cancel] using h.mul g

theorem Exact.high_inv (h : D.Exact x r) : D.high x⁻¹ (-r) := h.reciprocal

end BoxMoments.Scaling.Scale
