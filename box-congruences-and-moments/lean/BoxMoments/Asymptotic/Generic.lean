module

public import BoxMoments.Asymptotic.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Card

/-!
# Generic choices in growing finite sets

Use a free ultrafilter on the sequence index. On the space of choices
of sites take a second ultrafilter avoiding every family of bounded
multiples of the prescribed smaller power. Any relation holding on
generic choices then holds at more than this many sites.
-/

@[expose] public section

noncomputable section

open Filter Finset

namespace BoxMoments.Asymptotic

variable {A : Type*}

theorem select {P : ℕ → A → Prop} [Nonempty A] (h : ∀ᶠ i in U, ∃ a, P i a) :
    ∃ f : ℕ → A, ∀ᶠ i in U, P i (f i) := by
  classical
  refine ⟨fun i => Classical.epsilon (P i),?_⟩
  exact h.mono fun _ hi => Classical.epsilon_spec hi

theorem Scale.pos (S : Scale) (i : ℕ) : 0 < (S.N i : ℝ) := by
  exact_mod_cast (Nat.lt_trans Nat.one_pos (S.large i))

theorem Scale.dominates (S : Scale) {δ : ℝ} (hd : 0 < δ) (b : ℝ) :
    ∀ᶠ i in U, b < (S.N i : ℝ)^δ := by
  have h : Tendsto S.N (U : Filter ℕ) atTop := tendsto_atTop.2 S.eventually
  exact ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop.comp h)).eventually
    (eventually_gt_atTop b)

theorem Scale.compare (S : Scale) {δ α : ℝ} (hd : δ < α) (b : ℝ) :
    ∀ᶠ i in U, b * (S.N i : ℝ)^δ < (S.N i : ℝ)^α := by
  filter_upwards [S.dominates (sub_pos.mpr hd) b] with i hi
  have hm := mul_lt_mul_of_pos_right hi (Real.rpow_pos_of_pos (S.pos i) δ)
  rwa [← Real.rpow_add (S.pos i),sub_add_cancel] at hm

structure Family (A : Type*) where
  S : Scale
  E : ℕ → Finset A
  α : ℝ
  positive : 0 < α
  many : ∀ i, (S.N i : ℝ)^α ≤ (E i).card

namespace Family

variable (F : Family A)

def Few (t : ℕ → Finset A) :=
  ∃ C : ℕ, ∀ᶠ i in U, ((t i).card : ℝ) ≤ C * (F.S.N i : ℝ)^(F.α/2)

abbrev Site := { z : ℕ → A // ∀ᶠ i in U, z i ∈ F.E i }

variable [DecidableEq A]

def avoid : Filter F.Site where
  sets := {s | ∃ t, F.Few t ∧ ∀ z : F.Site, (∀ᶠ i in U, z.val i ∉ t i) → z ∈ s}
  univ_sets := ⟨fun _ => ∅,⟨0,by simp⟩,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨u,h,hu⟩ hs
    exact ⟨u,h,fun z hz => hs (hu z hz)⟩
  inter_sets := by
    rintro s t ⟨u,⟨C,hc⟩,hu⟩ ⟨v,⟨D,hd⟩,hv⟩
    refine ⟨fun i => u i ∪ v i,⟨C+D,?_⟩,fun z hz =>
      ⟨hu z (hz.mono fun i hi h => hi (mem_union_left _ h)),
        hv z (hz.mono fun i hi h => hi (mem_union_right _ h))⟩⟩
    filter_upwards [hc,hd] with i he hf
    rw [Nat.cast_add,add_mul]
    exact (Nat.cast_le.mpr (card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add he hf)

variable [Nonempty A]

instance live : F.avoid.NeBot := by
  rw [← forall_mem_nonempty_iff_neBot]
  rintro s ⟨t,⟨C,hc⟩,ht⟩
  have he : ∀ᶠ i in U, ∃ z ∈ F.E i, z ∉ t i := by
    filter_upwards [hc,F.S.compare (half_lt_self F.positive) C] with i hh hi
    exact exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp ((hh.trans_lt hi).trans_le (F.many i)))
  obtain ⟨z,hz⟩ := select he
  exact ⟨_,ht ⟨z,hz.mono fun _ h => h.1⟩ (hz.mono fun _ h => h.2)⟩

def generic := Ultrafilter.of F.avoid

theorem transfer {t : ℕ → Finset A}
    (h : ∀ᶠ z : F.Site in F.generic, ∀ᶠ i in U, z.val i ∈ t i) :
    ∀ᶠ i in U, (F.S.N i : ℝ)^(F.α/2) ≤ (t i).card := by
  by_contra! hn
  have he : F.Few t := ⟨1,hn.mono fun i hi => by rw [Nat.cast_one,one_mul]; exact hi.le⟩
  have hm : ∀ᶠ z : F.Site in F.avoid, ∀ᶠ i in U, z.val i ∉ t i := ⟨t,he,fun _ h => h⟩
  obtain ⟨z,hz,hw⟩ := (h.and (hm.filter_mono (Ultrafilter.of_le _))).exists
  obtain ⟨i,hi,hj⟩ := (hz.and hw).exists
  exact hj hi

end Family

end BoxMoments.Asymptotic
