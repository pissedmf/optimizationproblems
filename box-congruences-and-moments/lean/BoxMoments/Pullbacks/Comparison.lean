module

public import BoxMoments.Pullbacks.LeadingReduction
public import BoxMoments.Pullbacks.Paths
public import BoxMoments.Pullbacks.Identity

/-!
# Simultaneous comparison for the three constructed lists

These statements stop at pseudo-effectivity on the chosen resolved
space. They are independent of the fixed-pair height inequality.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks

open Geometry Asymptotic Relative Sections Support PathGeometry

variable {ι : Type*} [Fintype ι] {r K N : ℕ}
    {S : Scale} {V : Fibre S ι} {D : Families.Patch V} {pairs : FixedPair → Prop}

section Partial

variable [DecidableEq ι] {d : ι → ℕ}
    {G : Relative.Chart D r (partials d)} {R : Resolution pairs G}

theorem Leading.comparison (A : Relative.Leading.Graphs R) (h : Leading.Curves A) :
    ∃ (s : Finset (Option (Blocks ι r))) (w : Option (Blocks ι r) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • (Relative.Leading.list A).cls i) ∈ cone R.B.effective :=
  Deformations.comparison (Leading.reductions h)

end Partial

theorem Identity.comparison {G : Relative.Chart D r (empty ι)} {R : Resolution pairs G}
    (C : Coordinates R.B) (h : Identity.Curves R C) (hk : 0 < K) (hd : D.avoids K) :
    (Relative.Identity.list R C K).cls none ∈ cone R.B.effective := by
  obtain ⟨s,w,_,hw,he⟩ := (Identity.reductions hd h).comparison hk
  change (∑ i ∈ s, w i • (Relative.Identity.list R C K).cls i) ∈ cone R.B.effective at he
  have hz (i : Option Empty) : (Relative.Identity.list R C K).cls i =
      (Relative.Identity.list R C K).cls none := rfl
  rw [sum_congr rfl (fun i _ => congrArg (w i • ·) (hz i))] at he
  rwa [← sum_smul,hw,one_smul] at he

theorem Paths.comparison [DecidableEq ι]
    {Λ : Finset (ι → ℕ)} {hz : (0 : ι → ℕ) ∈ Λ}
    {G : Relative.Chart D r (Systems.tests Λ hz)} {R : Resolution pairs G}
    (A : Relative.Paths.Graphs R K N) (h : Paths.Curves A)
    {ρ : ℚ} (P : Cluster.Precision Λ K ρ N) (hk : 0 < K)
    (hr : 0 < (ρ:ℝ)) (hr' : (ρ:ℝ) < 1) (hd : 0 < Cluster.degree Λ) (hΛ : Path.Window Λ) :
    ∃ (s : Finset (Option (Labels Λ r))) (w : Option (Labels Λ r) → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • (Relative.Paths.list A ρ).cls i) ∈ cone R.B.effective :=
  (Paths.reductions h ρ).comparison P hk hr hr' hd hΛ

end BoxMoments.Pullbacks
