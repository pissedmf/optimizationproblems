module

public import BoxMoments.Incidence.Specialization
public import BoxMoments.Incidence.Height

/-!
# Constructing the incidence model

Specialize the general geometry once, to the universal incidence list.
All fields of the arithmetic model are constructed before invoking (V).
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Incidence

open Geometry Birational

variable {pairs : FixedPair → Prop} {d n : ℕ}

theorem realize (D : Resolution pairs (equations d (n+1))) : Nonempty (Model pairs d n) := by
  obtain ⟨p,A,hA,ha⟩ := D.upper
  obtain ⟨B,hB,hb⟩ := D.lower
  let u := includePoint D.U
  refine ⟨{
    Y := D.Y
    allowed := D.allowed
    U := domain D.U
    point := D.U.lifted ∘ u
    dense := dense_lifts D.U
    boundary := D.spread.bad
    integral := fun z => D.integral (u z)
    norm := fun q => D.E.norm q ∘ u
    exceptional := D.E.effective.along u
    frames := D.ideal.frames.along u (fun q z => enters_chart q z.val)
    m := D.embedding.m
    image := p
    B := A+B
    ample := fun z => (ha (u z)).trans (add_le_add le_rfl (le_add_of_nonneg_right hB))
    canonical := fun z => ?_ }⟩
  rw [Blowup.order_eq]
  exact (hb (u z)).trans (add_le_add le_rfl (le_add_of_nonneg_left hA))

theorem models (h : SmoothBlowups pairs) (d : ℕ) : Models pairs d := by
  intro n hn
  obtain ⟨D⟩ := h (Vars d (n+1)) n (by omega) (equations d (n+1)) ⟨0,nonzero_equation _⟩
  exact realize D

theorem resolved (hv : ∀ X, pairs X → X.inequality)
    (h : SmoothBlowups pairs) (d : ℕ) : Smooth.IncidenceHeight d :=
  height hv (models h d)

end BoxMoments.Incidence
