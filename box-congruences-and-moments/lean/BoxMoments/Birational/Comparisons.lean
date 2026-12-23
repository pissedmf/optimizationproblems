module

public import BoxMoments.Birational.Resolution

/-!
# Height inequalities for the affine resolution

The constants hold on one fixed principal open. They are chosen before
the exceptional set in the truncated inequality or any modulus.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace BoxMoments.Birational.Resolution

open Geometry LocalHeights Sections

variable {σ : Type} [Fintype σ] {n : ℕ} {pairs : FixedPair → Prop}
  {F : Equations σ n} (D : Resolution pairs F)

theorem pole_sum : D.T.represents (∑ j, D.V.pole j) (fun z => LocalHeights.poles z.val) := by
  have h (j : σ) : D.T.represents (D.V.pole j) (fun z => pole (z.val j)) := by
    simpa only [Space.aff,coordinate,LocalHeights.pole] using D.poles j
  have he := D.T.sum D.V.pole _ h
  rw [show (∑ j, fun z : D.U.domain => pole (z.val j)) =
      (fun z => LocalHeights.poles z.val) from by ext z : 1; rw [Finset.sum_apply]; rfl] at he
  exact he

def inequality : Below
    (fun z => -LocalHeights.poles z.val + (n:ℝ) • D.E.frame z) D.metric :=
  D.T.below (D.T.tensor (D.T.dual D.pole_sum) (D.T.power D.exceptional n))
    D.canonical D.V.divisor

theorem lower : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : D.U.domain,
    -Metrics.total z.val + n * D.E.effective.height z ≤ D.Y.hKD (D.U.lifted z) + B := by
  obtain ⟨B,hB,h⟩ := D.inequality.upper
  refine ⟨B,hB,fun z => ?_⟩
  simpa only [Function.comp_apply,map_add,map_neg,total_poles,map_smul,smul_eq_mul,
    Section.frame,total_effective,D.reads] using h z

theorem upper :
    ∃ (p : Fin (D.embedding.m+1) → MvPolynomial σ ℤ) (B : ℝ), 0 ≤ B ∧
      ∀ z : D.U.domain, D.Y.hA (D.U.lifted z) ≤
        Metrics.projective (fun i => eval z.val (p i)) + B := by
  obtain ⟨p,hp⟩ := D.embedding.inverse (Ω := D.U.domain) (free σ)
  obtain ⟨H⟩ := (hp D.U.lift Subtype.val D.U.represents).2
  obtain ⟨B,hB,h⟩ := H.upper
  refine ⟨p,B,hB,fun z => ?_⟩
  simpa only [Function.comp_apply,D.measuredA,total_primitive,Space.lifted] using h z

theorem integral (z : D.U.domain) : D.Y.contacts (D.U.lifted z) ⊆ D.spread.bad :=
  D.spread.integral _ z.val (D.U.aff z)

end BoxMoments.Birational.Resolution
