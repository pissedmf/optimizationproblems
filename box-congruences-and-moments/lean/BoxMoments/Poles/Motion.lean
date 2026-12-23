module

public import BoxMoments.Poles.Cost

/-!
# The successive specialization argument

The moving object is an infinite subset of a locus. Removing the last
round of evaluations gives another such subset whenever a different
tuple survived. Each step uses a boundary point of the whole locus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles.Problem

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (D : Problem k F α d)

def Large : Prop :=
  ∀ w, (slice D.initial w (Fintype.card ι) D.solutions).Infinite

theorem motion (hl : D.Large) : Nonempty (D.data.Motion d) := by
  let m := Fintype.card ι
  obtain ⟨w,hw⟩ := D.choose m
  refine ⟨⟨fun b J f => b ≤ m ∧ f ≤ D.m ∧ (slice D.initial w b (D.locus J f)).Infinite,
    fun b J f => b ≤ m ∧ f ≤ D.m ∧ (slice D.initial w b (D.locus J f)).Nonempty,?_,?_,?_,?_⟩⟩
  · refine ⟨le_rfl,le_rfl,?_⟩
    change (slice D.initial w (Fintype.card ι) (D.locus ∅ D.m)).Infinite
    rw [D.first]
    exact hl w
  · rintro b J f ⟨hb,hf,hu⟩
    obtain ⟨y,hy⟩ := limit hu
    have hd := hy.outside J D.initial (fun _ hx => hx.1.1)
    refine ⟨escaping y,hy.escapes,hd,D.cost y,budget hy,hb,
      fun p => (Nat.sub_le _ _).trans (hf p),D.reset J y,⟨?_,?_⟩,?_⟩
    · exact fun i hi => ite_eq_left hi
    · exact residual hy hd fun _ hx => hx.1.2
    exact retain hy (fun _ hx => hx.2)
  · rintro b J f ⟨hb,hf,x,hx⟩ hn _ hp
    refine ⟨by omega,hf,fun hfin => ?_⟩
    have he := hw (b-1) (by omega) J f hf hfin x (by rwa [Nat.sub_add_cancel hp])
    subst x
    exact hn ((D.original hf).mpr hx.1.2)
  rintro b f ⟨_,hf,x,hx⟩
  have he : x = D.initial := funext fun i => hx.1.1 i (mem_univ _)
  subst x
  exact (D.original hf).mpr hx.1.2

theorem finite_slice (h : ∀ J : Finset ι, J.Nonempty → D.data.cost d J < D.data.degree J) :
    ∃ w, (slice D.initial w (Fintype.card ι) D.solutions).Finite := by
  by_contra! hn
  obtain ⟨M⟩ := D.motion hn
  obtain ⟨J,hJ,hc⟩ := M.finish
  exact (h J hJ).not_ge hc

end BoxMoments.Poles.Problem
