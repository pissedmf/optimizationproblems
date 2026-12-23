module

public import BoxMoments.Geometry.Successive
public import BoxMoments.Geometry.Height

/-!
# Amplifying degrees by Frobenius

The comparison for the partial-coefficient list is obtained from the
deformation estimate, the local pole data and constancy of the source
genus. The bound for the dimension at each site is independent of the
Frobenius power.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

/-- The entries after the canonical class are indexed by a site and a
nonempty subset of the variables. -/
abbrev Blocks (ι : Type*) (r : ℕ) := Fin r × {J : Finset ι // J.Nonempty}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {d : ι → ℕ}

structure Deformation (d : ι → ℕ) (r : ℕ) (a : Option (Blocks ι r) → ℝ)
    (e : ℕ) (c : ℝ) where
  dimension : ℝ
  localDim : Fin r → ℝ
  data : Fin r → Contacts ι
  lower : -(e : ℝ) * a none + c ≤ dimension
  upper : dimension ≤ ∑ j, localDim j
  degrees : ∀ (j : Fin r) (J : {J : Finset ι // J.Nonempty}),
    (e : ℝ) * a (some (j,J)) =
      ((data j).cost d J.val : ℝ) - ((data j).degree J.val : ℝ)
  specialize : ∀ j, (Fintype.card ι : ℝ)^2 < localDim j → Nonempty ((data j).Motion d)

variable {a : Option (Blocks ι r) → ℝ} {e : ℕ} {c : ℝ}

theorem Deformation.site_bound (D : Deformation d r a e c) (he : 0 < e)
    (ha : ∀ i, a (some i) < 0) (j : Fin r) :
    D.localDim j ≤ (Fintype.card ι : ℝ)^2 := by
  by_contra! h
  obtain ⟨G⟩ := D.specialize j h
  obtain ⟨J,hJ,hb⟩ := G.finish
  have hn := mul_neg_of_pos_of_neg (by exact_mod_cast he : 0 < (e : ℝ)) (ha (j,⟨J,hJ⟩))
  rw [D.degrees] at hn
  exact hn.not_ge (sub_nonneg.mpr (Nat.cast_le.mpr hb))

theorem Deformation.dimension_bound (D : Deformation d r a e c) (he : 0 < e)
    (ha : ∀ i, a (some i) < 0) :
    -(e : ℝ) * a none + c ≤ (r : ℝ) * (Fintype.card ι : ℝ)^2 := by
  refine D.lower.trans (D.upper.trans ?_)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => D.site_bound he ha j)

/-- Only an unbounded set of powers is required. -/
def Moving (d : ι → ℕ) (r : ℕ) (N : Numerical (Option (Blocks ι r))) : Prop :=
  ∀ a ∈ N.ray, ∃ c : ℝ, ∃ᶠ e : ℕ in atTop, Nonempty (Deformation d r a e c)

theorem Moving.no_negative {N : Numerical (Option (Blocks ι r))} (h : Moving d r N) :
    ∀ a ∈ N.ray, ¬∀ i, a i < 0 := by
  intro a ha hn
  obtain ⟨c,hc⟩ := h a ha
  have hp := neg_pos.mpr (hn none)
  let B := (r : ℝ) * (Fintype.card ι : ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt ((B-c)/(-a none))
  obtain ⟨e,⟨D⟩,he⟩ := (hc.and_eventually (eventually_gt_atTop k)).exists
  have he' := (div_lt_iff₀ hp).mp (hk.trans (Nat.cast_lt.mpr he))
  have hh := D.dimension_bound (by omega) (fun i => hn (some i))
  unfold B at he'
  linarith

theorem Moving.comparison {N : Numerical (Option (Blocks ι r))} (h : Moving d r N) :
    N.Meets := N.comparison h.no_negative

end BoxMoments.Geometry
