module

public import BoxMoments.LocalHeights.Minimum
public import BoxMoments.LocalHeights.Inverse

/-!
# Tuples on one fixed inverse chart

The restriction on the auxiliary prime is the original chart condition.
A choice of the excluded points of the target may change the chart. It
does not affect the homogeneous polynomials of the inverse.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections

variable {ι κ L : Type*} [Fintype κ] {S : Scale} {V : Fibre S ι}
    {r : ℕ} {T : Tests ι κ L}

structure Chart (V : Fibre S ι) (r : ℕ) (T : Tests ι κ L) where
  W : Opens V (Fin r) κ
  valid : Set ℕ
  large : valid ∈ U

structure Site (Q : Chart V r T) where
  i : ℕ
  p : ℕ
  x : Fin r → ι → ℤ
  c : κ → ℤ
  good : i ∈ Q.valid
  admissible : Admissible Q.W T i p x c

variable {Q : Chart V r T}

theorem Site.nonzero (z : Site Q) (j : Fin r) (l : L) : T.eval l (z.x j) z.c ≠ 0 := by
  intro he
  have h := z.admissible.tests j l
  simp [he] at h

abbrev Differences (r : ℕ) (ι : Type*) := Fin r × Fin r × ι

def differences (z : Site Q) (a : Differences r ι) := z.x a.1 a.2.2 - z.x a.2.1 a.2.2

theorem differences_dvd (z : Site Q) (a : Differences r ι) :
    (z.p : ℤ) ∣ differences z a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,differences,Int.cast_sub,sub_eq_zero]
  exact congrFun (z.admissible.same a.1 a.2.1) a.2.2

def allowed (Q : Chart V r T) (p : ℕ) (z : Site Q) :=
  (∀ j, ¬p ∣ (MvPolynomial.eval (z.x j) (specialize Q.W.chart z.i)).natAbs) ∧
    (∀ j l, ¬p ∣ (T.eval l (z.x j) z.c).natAbs)

structure Exceptional (Q : Chart V r T) where
  norm : ℕ → Site Q → ℝ
  effective : Metrics.Effective norm
  frames : Metrics.Frames norm (allowed Q) differences

namespace Exceptional

def metric (D : Exceptional Q) := ofEffective D.effective

theorem lower (D : Exceptional Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Real.log (z.p:ℝ) ≤ Sections.total (D.metric z) + C := by
  obtain ⟨C,hC,h⟩ := D.effective.lower D.frames
  refine ⟨C,hC,fun z => ?_⟩
  rw [metric,total_effective]
  refine h z z.p z.admissible.prime.pos ?_ (differences_dvd z)
  rw [z.admissible.prime.primeFactors]
  intro p hp
  rw [mem_singleton] at hp
  subst p
  exact ⟨z.admissible.chart,z.admissible.tests⟩

end Exceptional

end BoxMoments.LocalHeights
