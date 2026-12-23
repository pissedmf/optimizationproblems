module

public import BoxMoments.Cluster.Interpolation
public import BoxMoments.Geometry.Deformation

/-!
# Simultaneous comparison for both path lists

In each deformation estimate the parameters are charged only once.
Clustered interpolation and identity interpolation cancel the two
respective correction terms in the first comparison class.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.PathGeometry

open Geometry Cluster

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)}
  {K N r s e : ℕ} {ρ c : ℝ}

abbrev Labels (Λ : Finset (ι → ℕ)) (r : ℕ) := Fin r × Λ

structure Motion (Λ : Finset (ι → ℕ)) (K N : ℕ) (ρ : ℝ) (r : ℕ)
    (a : Option (Labels Λ r) → ℝ) (c : ℝ) (s e : ℕ) where
  data : Fin r → Data ι
  dimension : ℝ
  F : ℝ
  localDim : Fin r → ℝ
  lower : -(e : ℝ) * a none + c + r * (Fintype.card ι : ℝ) * rate K * F ≤ dimension
  upper : dimension ≤ ∑ j, localDim j
  common : ∀ j, (data j).total = F
  support : ∀ j, (data j).s ≤ s
  degrees : ∀ j (v : Λ), (e : ℝ) * a (some (j,v)) =
    weight v.val (data j).heights - (1-ρ)*(data j).reduced N
  move : ∀ j, (Fintype.card ι : ℝ) * (∑ p, (count K ((data j).m p) : ℝ)) < localDim j →
    Nonempty (Growth (data j) Λ K N ρ)

structure FixedMotion (ι : Type*) [Fintype ι] (K r : ℕ) (a c : ℝ) (e : ℕ) where
  dimension : ℝ
  H : Fin r → ℕ
  localDim : Fin r → ℝ
  lower : -(e : ℝ) * a + c + (Fintype.card ι : ℝ)/K * (∑ j, (H j : ℝ)) ≤ dimension
  upper : dimension ≤ ∑ j, localDim j
  move : ∀ j (m : ℕ), (Fintype.card ι : ℝ) * m < localDim j →
    Nonempty (Escape ι K m (H j))

theorem Motion.bound {a : Option (Labels Λ r) → ℝ} (D : Motion Λ K N ρ r a c s e)
    (Q : Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1)
    (hd : 0 < degree Λ) (he : 0 < e) (ha : ∀ i, a (some i) < 0) :
    -(e : ℝ) * a none + c ≤ r * (Fintype.card ι : ℝ) * s := by
  have hs (j) : (D.data j).Strict Λ N ρ := by
    intro v
    rw [← sub_neg,← D.degrees]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr he) (ha _)
  have hu (j) : D.localDim j ≤ (Fintype.card ι : ℝ) * (rate K * D.F + s) := by
    apply (interpolation Q hk hr hr' hd (hs j) (D.move j)).trans
    rw [D.common]
    exact mul_le_mul_of_nonneg_left (by gcongr; exact D.support j) (Nat.cast_nonneg _)
  have h := D.lower.trans (D.upper.trans (sum_le_sum (s := univ) fun j _ => hu j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

theorem FixedMotion.bound {a : ℝ} (D : FixedMotion ι K r a c e) (hk : 0 < K) :
    -(e : ℝ) * a + c ≤ r * (Fintype.card ι : ℝ) := by
  have hu (j) : D.localDim j ≤ (Fintype.card ι : ℝ)/K * D.H j + Fintype.card ι := by
    apply (identities hk (D.move j)).trans
    exact le_of_eq (by ring)
  have h := D.lower.trans (D.upper.trans (sum_le_sum (s := univ) fun j _ => hu j))
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

theorem slope {z A : ℝ} (hz : z < 0) (h : ∃ᶠ e : ℕ in atTop, -(e : ℝ) * z + c ≤ A) :
    False := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((A-c)/(-z))
  obtain ⟨e,he,hk'⟩ := (h.and_eventually (eventually_gt_atTop k)).exists
  have hl := (div_lt_iff₀ (neg_pos.mpr hz)).mp (hk.trans (Nat.cast_lt.mpr hk'))
  linarith

def Moving (Λ : Finset (ι → ℕ)) (K N : ℕ) (ρ : ℝ) (r : ℕ)
    (Y : Numerical (Option (Labels Λ r))) : Prop :=
  ∀ a ∈ Y.ray, ∃ c s, ∃ᶠ e : ℕ in atTop, Nonempty (Motion Λ K N ρ r a c s e)

def FixedMoving (ι : Type*) [Fintype ι] (K r : ℕ) (Y : Numerical (Option Empty)) : Prop :=
  ∀ a ∈ Y.ray, ∃ c, ∃ᶠ e : ℕ in atTop, Nonempty (FixedMotion ι K r (a none) c e)

theorem Moving.compare {Y : Numerical (Option (Labels Λ r))} (h : Moving Λ K N ρ r Y)
    (Q : Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) (hd : 0 < degree Λ) :
    ∀ a ∈ Y.ray, ¬∀ i, a i < 0 := by
  intro a ha hn
  obtain ⟨c,s,hh⟩ := h a ha
  apply slope (A := r * (Fintype.card ι : ℝ) * s) (c := c) (hn none)
  exact (hh.and_eventually (eventually_gt_atTop 0)).mono fun _ ⟨⟨D⟩,he⟩ =>
    D.bound Q hk hr hr' hd he (fun i => hn (some i))

theorem FixedMoving.compare {Y : Numerical (Option Empty)} (h : FixedMoving ι K r Y)
    (hk : 0 < K) : ∀ a ∈ Y.ray, ¬∀ i, a i < 0 := by
  intro a ha hn
  obtain ⟨c,hh⟩ := h a ha
  apply slope (A := r * (Fintype.card ι : ℝ)) (c := c) (hn none)
  exact hh.mono fun _ ⟨D⟩ => D.bound hk

end BoxMoments.PathGeometry
