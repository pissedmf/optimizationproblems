module

public import BoxMoments.Patches.Ready

/-!
# Projections and moving coordinates

A bound on the size of a fibre survives taking images which retain
that coordinate. It also excludes a constant coordinate on a large
injective polynomial parametrization.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Patch

variable {ι κ : Type*} {E : Finset ι} {T : Finset κ} {f : ι → ℤ}
  {g : κ → ℤ} {M : ℝ} {s : Finset ℤ} {P : ℤ[X]}

def FibreBound (E : Finset ι) (f : ι → ℤ) (M : ℝ) :=
  ∀ a : ℤ, ((E.filter (fun i => f i = a)).card:ℝ) ≤ M

theorem FibreBound.mono (h : FibreBound E f M) {L : ℝ} (hl : M ≤ L) : FibreBound E f L :=
  fun a => (h a).trans hl

theorem FibreBound.subset (h : FibreBound E f M) {U : Finset ι} (hu : U ⊆ E) : FibreBound U f M :=
  fun a => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (h a)

theorem FibreBound.image [DecidableEq κ] (h : FibreBound E f M) (r : ι → κ)
    (hr : ∀ i ∈ E, g (r i) = f i) : FibreBound (E.image r) g M := by
  intro a
  apply le_trans _ (h a)
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn r
  intro z hz
  obtain ⟨hz,hg⟩ := mem_filter.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact ⟨i,mem_filter.mpr ⟨hi,(hr i hi).symm.trans hg⟩,rfl⟩

theorem FibreBound.pull (h : FibreBound E f M) (r : κ → ι) (hr : ∀ i ∈ T, r i ∈ E)
    (hi : Set.InjOn r T) : FibreBound T (fun i => f (r i)) M := by
  intro a
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn r ?_ (hi.mono ?_))) (h a)
  · intro i him
    exact mem_filter.mpr ⟨hr _ (mem_filter.mp him).1,(mem_filter.mp him).2⟩
  exact coe_subset.mpr (filter_subset _ _)

theorem FibreBound.moving (h : FibreBound s (fun i => P.eval i) M) (hc : M < s.card) :
    0 < P.natDegree := by
  by_contra! he
  have hh := h (P.coeff 0)
  have hv (i : ℤ) : P.eval i = P.coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),eval_C]
  simp only [hv,filter_true] at hh
  exact hc.not_ge hh

theorem FibreBound.count [DecidableEq κ] (h : FibreBound E f M) (r : ι → κ)
    (hr : ∀ i ∈ E, g (r i) = f i) :
    (E.card:ℝ) ≤ (E.image r).card * M := by
  rw [card_eq_sum_card_image r E,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h (g z))
  intro i hi
  obtain ⟨hj,rfl⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hj,(hr i hj).symm⟩

theorem FibreBound.large_image [DecidableEq κ] {G : ℕ} {α β : ℝ}
    (h : FibreBound E f ((G:ℝ)^β)) (r : ι → κ) (hr : ∀ i ∈ E, g (r i) = f i)
    (hg : 0 < G) (hc : (G:ℝ)^α ≤ E.card) :
    (G:ℝ)^(α-β) ≤ (E.image r).card := by
  rw [Real.rpow_sub (by positivity),div_le_iff₀ (by positivity)]
  exact hc.trans (h.count r hr)

end BoxMoments.Patch
