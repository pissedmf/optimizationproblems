module

public import BoxMoments.LocalHeights.Evaluations

/-!
# Partial coefficients on the lifted tuple

The two ideal norms on the affine locus determine the entire local
contribution. All comparison classes are evaluated on the same lift.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {r : ℕ} {S : Scale}
    {V : Fibre S ι} {P : Parameters S} {pairs : Datum → Prop}

def testsAt (d : ι → ℕ) {Q : Chart V r (partials d)} (z : Site Q) (i : Fin r) :=
  (partials d).eval ∅ (z.x i) z.c

def partialAt (d : ι → ℕ) {Q : Chart V r (partials d)} (j : Blocks ι r) (z : Site Q) :=
  (partials d).eval j.2.val (z.x j.1) z.c

def block (d : ι → ℕ) {Q : Chart V r (partials d)} (j : Blocks ι r) (z : Site Q) :=
  ∑ k ∈ j.2.val, (d k:ℝ) • pole (z.x j.1 k)

theorem total_block {Q : Chart V r (partials d)} (j : Blocks ι r) (z : Site Q) :
    Sections.total (block d j z) = ∑ k ∈ j.2.val, (d k:ℝ) * hInt (z.x j.1 k) := by
  simp only [block,map_sum,map_smul,pole,total_primitive,smul_eq_mul]

structure Leading (V : Fibre S ι) (d : ι → ℕ) (R : Inverse P r ι (Grid.rect d))
    (H : Sections.Model pairs (Option (Blocks ι r))) (O : H.Y.Point → Prop) where
  lift : Lift V (partials d) R H O
  F : Minimum (testsAt d (Q := lift.chart))
  E : ∀ j, Quotient (testsAt d (Q := lift.chart)) (partialAt d j)
  main : Equivalent (fun z => H.metric (lift.point z) none)
    (fun z => lift.before z + (2:ℝ) • lift.base z + (1:ℝ) • F.metric z)
  others : ∀ j, Equivalent (fun z => H.metric (lift.point z) (some j))
    (fun z => block d j z - (1:ℝ) • (E j).metric z)

namespace Leading

variable {R : Inverse P r ι (Grid.rect d)}
    {H : Sections.Model pairs (Option (Blocks ι r))} {O : H.Y.Point → Prop}
    (D : Leading V d R H O)

theorem precision (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Site D.lift.chart) j,
      gain (content d z.x z.c) (partialAt d j z) ≤ Sections.total ((D.E j).metric z) + C := by
  apply uniform (l := fun j z => gain (content d z.x z.c) (partialAt d j z))
    (r := fun j z => Sections.total ((D.E j).metric z))
  intro j
  obtain ⟨A,hA,h⟩ := (D.E j).bound
  let i : Fin r := ⟨0,by omega⟩
  exact ⟨A,hA,fun z => h z (content_pos i (z.nonzero i ∅)) (z.nonzero _ _)⟩

include D in
theorem bounds (hr : 3 ≤ r) (b : ℕ) :
    ∃ (W : Opens V (Fin r) (Grid.rect d)) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (partials d) i p x c → HasSize (S.N i) b x c →
        ∃ y, O y ∧ Nonempty (Pullback d H.heights y (S.N i) p x c P.slope (R.slope b) B) := by
  obtain ⟨A,hA,ha⟩ := D.lift.diagonal hr b
  obtain ⟨B,hB,hb⟩ := D.F.bound (fun z i => z.nonzero i ∅)
  obtain ⟨C,hC,hc⟩ := D.precision hr
  obtain ⟨E,hE,he⟩ := combination D.main
  obtain ⟨F,hF,hf⟩ := remaining (a := fun j z => H.metric (D.lift.point z) (some j))
    (b := block d) (c := fun j => (D.E j).metric) D.others
  let M := A+B+C+E+F
  have hm : A ≤ M := by unfold M; linarith
  refine ⟨D.lift.chart.W,M,hA.trans hm,?_⟩
  filter_upwards [D.lift.chart.large,ha M hm] with i hi hd p x c hw hx
  let z : Site D.lift.chart := ⟨i,p,x,c,hi,hw⟩
  obtain ⟨diag,h₁,h₂⟩ := hd z rfl hx
  refine ⟨D.lift.point z,D.lift.inside z,⟨⟨diag,Sections.total (D.F.metric z),
    fun j => Sections.total ((D.E j).metric z),?_,?_,?_,?_⟩⟩⟩
  · rw [h₁,h₂]
    exact (he z).trans (by simp only [one_mul]; exact add_le_add le_rfl (by unfold M; linarith))
  · exact fun j => (hb z j).trans (add_le_add le_rfl (by unfold M; linarith))
  · exact fun j => (hc z j).trans (add_le_add le_rfl (by unfold M; linarith))
  intro j
  have hh := hf z j
  rw [one_mul,total_block] at hh
  exact hh.trans (add_le_add le_rfl (by unfold M; linarith))

end Leading

end BoxMoments.LocalHeights
