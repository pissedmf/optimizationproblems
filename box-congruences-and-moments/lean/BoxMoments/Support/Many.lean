module

public import BoxMoments.Asymptotic.Generic

/-!
# Thickness of internal sets

The index tends to infinity along the free ultrafilter used for
parametrization. A family is large at level t if its cardinality divided
by the scale to the power t tends to infinity along that ultrafilter.
Finite partitions preserve largeness on at least one part.
-/

@[expose] public section

noncomputable section

open Filter Finset

namespace BoxMoments.Support

open Asymptotic

variable {A : Type*}

abbrev GroupOf (A : Type*) := ℕ → Finset A

/-- Internal containment and membership. -/
def Within (T E : GroupOf A) := ∀ᶠ i in U, T i ⊆ E i

def On (x : ℕ → A) (E : GroupOf A) := ∀ᶠ i in U, x i ∈ E i

def Many (S : Scale) (t : ℝ) (E : GroupOf A) : Prop :=
  ∀ C : ℕ, ∀ᶠ i in U, C * (S.N i : ℝ)^t < (E i).card

variable {E T V : GroupOf A} {x : ℕ → A} {S : Scale} {t : ℝ}

theorem Within.refl (E : GroupOf A) : Within E E :=
  Eventually.of_forall fun _ => Subset.refl _

theorem Within.trans (h : Within V T) (g : Within T E) : Within V E :=
  (h.and g).mono fun _ hi => Subset.trans hi.1 hi.2

theorem On.mono (h : On x T) (g : Within T E) : On x E :=
  (h.and g).mono fun _ hi => hi.2 hi.1

theorem Many.mono (h : Many S t T) (g : Within T E) : Many S t E := by
  intro C
  filter_upwards [h C,g] with i hi hg
  exact hi.trans_le (Nat.cast_le.mpr (card_le_card hg))

theorem Many.weaken (h : Many S t T) {u : ℝ} (hu : u ≤ t) : Many S u T := by
  intro C
  filter_upwards [h C] with i hi
  have hn : 1 ≤ (S.N i : ℝ) := by exact_mod_cast (S.large i).trans' (by decide : 1 ≤ 2)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hu)
    (Nat.cast_nonneg _)) hi

theorem Many.split (h : Many S t E)
    (hcard : ∀ᶠ i in U, (E i).card ≤ (T i).card + (V i).card) :
    Many S t T ∨ Many S t V := by
  by_contra! hn
  obtain ⟨ht,hv⟩ := hn
  unfold Many at ht hv
  push Not at ht hv
  obtain ⟨C,hC⟩ := ht
  obtain ⟨D,hD⟩ := hv
  obtain ⟨i,he,hi,hh,hj⟩ := ((h (C+D)).and (hcard.and (hC.and hD))).exists
  rw [Nat.cast_add,add_mul] at he
  have hk := (Nat.cast_le (α := ℝ)).mpr hi
  rw [Nat.cast_add] at hk
  exact he.not_ge (hk.trans (add_le_add hh hj))

theorem Many.partition (h : Many S t E) (P : ℕ → A → Prop) [∀ i, DecidablePred (P i)] :
    Many S t (fun i => (E i).filter (P i)) ∨
    Many S t (fun i => (E i).filter fun x => ¬ P i x) :=
  h.split (Eventually.of_forall fun _ => (card_filter_add_card_filter_not _).symm.le)

variable [Nonempty A]

theorem Many.site (h : Many S t E) : ∃ x, On x E := by
  apply select
  filter_upwards [h 0] with i hi
  rw [Nat.cast_zero,zero_mul] at hi
  exact card_pos.mp (Nat.cast_pos.mp hi)

theorem Many.two (h : Many S t E) (ht : 0 ≤ t) :
    ∃ x y, On x E ∧ On y E ∧ ∀ᶠ i in U, x i ≠ y i := by
  have hh : ∀ᶠ i in U, ∃ z : A × A, z.1 ∈ E i ∧ z.2 ∈ E i ∧ z.1 ≠ z.2 := by
    filter_upwards [h 1] with i hi
    rw [Nat.cast_one,one_mul] at hi
    have hn : 1 ≤ (S.N i : ℝ) := by exact_mod_cast (S.large i).trans' (by decide : 1 ≤ 2)
    have he := (Real.one_le_rpow hn ht).trans_lt hi
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by exact_mod_cast he : 1 < (E i).card)
    exact ⟨(a,b),ha,hb,hab⟩
  obtain ⟨z,hz⟩ := select hh
  exact ⟨fun i => (z i).1,fun i => (z i).2,hz.mono fun _ e => e.1,
    hz.mono fun _ e => e.2.1,hz.mono fun _ e => e.2.2⟩

end BoxMoments.Support
