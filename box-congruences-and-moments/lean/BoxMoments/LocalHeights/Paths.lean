module

public import BoxMoments.LocalHeights.Evaluations
public import BoxMoments.PathGeometry.Model

/-!
# Path congruences on the lifted tuple

The local generators are used only on the open where each site has
a nonzero witness. No lower bound at a prime outside that open is
required beyond the one for an effective divisor.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.LocalHeights

open Geometry Asymptotic Support Sections Systems PathGeometry

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
    {hz : (0 : ι → ℕ) ∈ Λ} {r K : ℕ} {S : Scale}
    {V : Fibre S ι} {P : Parameters S} {pairs : Datum → Prop} {ρ : ℝ}

def system {Q : Chart V r (tests Λ hz)} (z : Site Q) (j : Labels Λ r) :=
  evaluate Λ z.c j.2 (z.x j.1)

theorem system_ne {Q : Chart V r (tests Λ hz)} (z : Site Q) (j : Labels Λ r) :
    system z j ≠ 0 := by
  rw [system,← evaluates hz]
  exact z.nonzero j.1 j.2

structure Paths (V : Fibre S ι) (hz : (0 : ι → ℕ) ∈ Λ) (K : ℕ) (ρ : ℝ)
    (R : Inverse P r ι (Entries Λ)) (H : Sections.Model pairs (Option (Labels Λ r)))
    (O : H.Y.Point → Prop) where
  lift : Lift V (tests Λ hz) R H O
  F : Minimum (system (Q := lift.chart))
  E : Clean K (Site.x (Q := lift.chart)) Site.c
  main : Equivalent (fun z => H.metric (lift.point z) none)
    (fun z => lift.before z + (2:ℝ) • lift.base z + correction ι K r • F.metric z)
  others : ∀ j, Equivalent (fun z => H.metric (lift.point z) (some j))
    (fun z => weighted j.2.val (z.x j.1) - (1-ρ) • E.metric z)

namespace Paths

variable {R : Inverse P r ι (Entries Λ)}
    {H : Sections.Model pairs (Option (Labels Λ r))} {O : H.Y.Point → Prop}
    (D : Paths V hz K ρ R H O)

include D in
theorem bounds (hr : 3 ≤ r) (b : ℕ) :
    ∃ (W : Opens V (Fin r) (Entries Λ)) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ i in U, ∀ p x c, Admissible W (tests Λ hz) i p x c → HasSize (S.N i) b x c →
        ∃ y, O y ∧ Nonempty
          (Congruence K ρ H.heights y (S.N i) p x c P.slope (R.slope b) B) := by
  obtain ⟨A,hA,ha⟩ := D.lift.diagonal hr b
  obtain ⟨B,hB,hb⟩ := D.F.bound system_ne
  obtain ⟨C,hC,hc⟩ := D.E.bound
  obtain ⟨E,hE,he⟩ := combination D.main
  obtain ⟨F,hF,hf⟩ := remaining (a := fun j z => H.metric (D.lift.point z) (some j))
    (b := fun j z => weighted j.2.val (z.x j.1)) (c := fun _ => D.E.metric) D.others
  let M := A+B+C+E+F
  have hm : A ≤ M := by unfold M; linarith
  refine ⟨D.lift.chart.W,M,hA.trans hm,?_⟩
  filter_upwards [D.lift.chart.large,ha M hm] with i hi hd p x c hw hx
  let z : Site D.lift.chart := ⟨i,p,x,c,hi,hw⟩
  obtain ⟨diag,h₁,h₂⟩ := hd z rfl hx
  refine ⟨D.lift.point z,D.lift.inside z,⟨⟨diag,Sections.total (D.F.metric z),
    Sections.total (D.E.metric z),?_,?_,?_,?_⟩⟩⟩
  · rw [h₁,h₂]
    exact (he z).trans (add_le_add le_rfl (by unfold M; linarith))
  · exact fun j e => (hb z (j,e)).trans (add_le_add le_rfl (by unfold M; linarith))
  · exact (hc z).trans (add_le_add le_rfl (by unfold M; linarith))
  intro j
  have hh := hf z j
  rw [total_weighted] at hh
  exact hh.trans (add_le_add le_rfl (by unfold M; linarith))

end Paths

end BoxMoments.LocalHeights
