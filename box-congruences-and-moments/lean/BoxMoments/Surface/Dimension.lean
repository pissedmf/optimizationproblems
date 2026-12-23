module

public import BoxMoments.Surface.Family
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Function field of the fourth-root surface

The first two coordinates recover the two parameters rationally.
Taking transcendence degree proves the dimension claim.
-/

@[expose] public section

noncomputable section

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace BoxMoments.Surface

variable {L : Type} [Field L] [CharZero L] [Algebra ℂ L]

def surface (b : ℕ) (x : Fin 2 → L) := four (1+x 0) ((x 0)^b*x 1)

theorem recover (b : ℕ) {x : Fin 2 → L} (ht : x 0 ≠ 0) :
    adjoin ℂ (Set.range (surface b x)) = adjoin ℂ (Set.range x) := by
  let E := adjoin ℂ (Set.range x)
  let F := adjoin ℂ (Set.range (surface b x))
  have hs (i) : surface b x i ∈ F := subset_adjoin _ _ ⟨i,rfl⟩
  have hx (i) : x i ∈ E := subset_adjoin _ _ ⟨i,rfl⟩
  have ha := E.add_mem E.one_mem (hx 0)
  have hu := E.mul_mem (pow_mem (hx 0) b) (hx 1)
  have hI := E.mul_mem (E.algebraMap_mem Complex.I) ha
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl|rfl|rfl|rfl
    · exact E.add_mem ha hu
    · exact E.add_mem (E.neg_mem ha) hu
    · exact E.sub_mem hI hu
    · exact E.sub_mem (E.neg_mem hI) hu
  have htwo : (2:L) ∈ F := by simp
  have h0 : x 0 ∈ F := by
    have he : (surface b x 0 - surface b x 1)/2 - 1 = x 0 := by
      simp [surface,four]
      ring
    exact he ▸ F.sub_mem (F.div_mem (F.sub_mem (hs 0) (hs 1)) htwo) F.one_mem
  have h1 : x 1 ∈ F := by
    have he : (surface b x 0 + surface b x 1)/2 = (x 0)^b*x 1 := by
      simp [surface,four]
      ring
    have hv := F.div_mem (F.add_mem (hs 0) (hs 1)) htwo
    rw [he] at hv
    exact (mul_div_cancel_left₀ (x 1) (pow_ne_zero b ht)) ▸ F.div_mem hv (pow_mem h0 b)
  rintro _ ⟨i,rfl⟩
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · exact h0
  · exact h1

theorem dimension (b : ℕ) {x : Fin 2 → L} (h : AlgebraicIndependent ℂ x) :
    Algebra.trdeg ℂ (adjoin ℂ (Set.range (surface b x))) = 2 := by
  have ht : x 0 ≠ 0 := by
    intro he
    apply h.transcendental 0
    rw [he]
    exact (isIntegral_zero).isAlgebraic
  rw [recover b ht,← trdeg_add_eq ℂ (Algebra.adjoin ℂ (Set.range x)),
    trdeg_eq_zero (R := Algebra.adjoin ℂ (Set.range x)),add_zero,
    ← h.aevalEquiv.trdeg_eq,MvPolynomial.trdeg_of_isDomain]
  simp

end BoxMoments.Surface
