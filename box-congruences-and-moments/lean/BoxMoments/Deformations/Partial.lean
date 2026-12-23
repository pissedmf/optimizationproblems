module

public import BoxMoments.Deformations.Estimate
public import BoxMoments.Deformations.Recovery
public import BoxMoments.Poles.Conclusion
public import BoxMoments.Geometry.Deformation

/-!
# The deformation data for the partial-coefficient comparison

The target at each site is the contact locus of Lemma 2.2. Its
contribution to the upper bound is the minimum size of a finite cut.
If that number exceeds the square of the number of variables then
the successive-pole argument supplies the motion used in Section 3.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Deformations

open Dimension Geometry Poles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r e f : ℕ}
    {C : Profile} {a : Option (Blocks ι r) → ℝ}
    {k F α : Type*} [Field k] [Field F] [Algebra k F]

def cost (D : Problem k F α d) := number (pack '' D.solutions) (pack D.initial)

theorem motion [IsAlgClosed k] (D : Problem k F α d)
    (h : (Fintype.card ι:ℝ)^2 < (cost D:ℝ)) : Nonempty (D.data.Motion d) := by
  apply D.motion
  intro w hw
  have ht := number_slice hw
  change cost D ≤ _ at ht
  exact h.not_ge (by rw [sq]; exact_mod_cast ht)

structure Partial (k F α : Type*) [Field k] [Field F] [Algebra k F] (C : Profile)
    (d : ι → ℕ) (r e f : ℕ) (a : Option (Blocks ι r) → ℝ) where
  chart : Chart k C e (e*f)
  tangent : Tangent chart
  site : Fin r → Problem k F α d
  common : ∀ j, ∑ p, (site j).m p = e*f
  recovery : Recovery chart.family (fun j => pack '' (site j).solutions)
    (fun j => pack (site j).initial)
  degrees : ∀ j (J : {J : Finset ι // J.Nonempty}), (e:ℝ) * a (some (j,J)) =
    ((site j).data.cost d J.val:ℝ) - ((site j).data.degree J.val:ℝ)

namespace Partial

variable [IsAlgClosed k] (D : Partial k F α C d r e f a)

theorem upper : (D.tangent.remaining:ℝ) ≤ ∑ j, (cost (D.site j):ℝ) := by
  obtain ⟨H⟩ := D.recovery.project
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (D.tangent.upper H)

def deformation (ha : a none = C.degree + f) : Deformation d r a e C.constant where
  dimension := D.tangent.remaining
  localDim j := cost (D.site j)
  data j := (D.site j).data
  lower := by
    have hl := D.tangent.lower
    rw [Nat.cast_mul] at hl
    rw [ha]
    linarith only [hl]
  upper := D.upper
  degrees := D.degrees
  specialize j := motion (D.site j)

end Partial

end BoxMoments.Deformations
