module

public import BoxMoments.Counting.Freeze

/-!
# From the strict partial coefficient estimate to Theorem 1.3

The choice of large and small boxes is explicit. The short estimate
on the specialized polynomials is needed only for finitely many
degree vectors.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Leading

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {K C α γ ε τ : ℝ}

theorem Strict.enlarge (h : Strict d α γ K) {K' : ℝ} (hk : K ≤ K') : Strict d α γ K' := by
  refine ⟨h.nonneg.trans hk, ?_⟩
  intro q hq c a H hp E he hg
  exact (h.bound q hq c a H hp E he hg).trans
    (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (volume_nonneg _) _))

omit [Fintype ι] in
theorem Strict.empty (d : ι → ℕ) (A : Finset ι) (ha : ¬A.Nonempty) (α γ : ℝ) :
    Strict (keep A d) α γ 1 := by
  have he : IsEmpty A := ⟨fun i => ha ⟨i, i.property⟩⟩
  refine ⟨zero_le_one, ?_⟩
  intro q _ c a H _ E hE _
  refine (Nat.cast_le.mpr (card_le_card hE)).trans ?_
  rw [sites_card]
  simp [volume, vol]

/-- Move the implicit constant outside the finite choice of active coordinates. -/
theorem strict_uniform (h : ∀ A : Finset ι, A.Nonempty → ∃ K, Strict (keep A d) α γ K) :
    ∃ K, ∀ A : Finset ι, Strict (keep A d) α γ K := by
  have hh (A : Finset ι) : ∃ K, Strict (keep A d) α γ K := by
    by_cases hn : A.Nonempty
    · exact h A hn
    · exact ⟨1, Strict.empty d A hn α γ⟩
  choose k hk using hh
  exact ⟨∑ A, k A, fun A => (hk A).enlarge (single_le_sum (fun B _ => (hk B).nonneg) (mem_univ A))⟩

/-- The endpoint with numerical choices left as inequalities for reuse. -/
theorem short_of_strict (hd : ∀ i, 0 < d i) (hc : 1 ≤ C) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hg : 0 < γ) (hgt : γ + γ = τ * τ)
    (hexp : (Fintype.card ι : ℝ) * τ + τ + α ≤ ε)
    (h : ∀ A : Finset ι, Strict (keep A d) α γ K) :
    Short d C ε (max (C ^ γ⁻¹) (3 ^ Fintype.card ι * K)) := by
  have hk := (h ∅).nonneg
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨by positivity, ?_⟩
  intro q hq c a H hH E hs hgood
  have hm := volume_ge_one hH
  have hp := zero_lt_one.trans_le hm
  by_cases hlarge : C ≤ volume H ^ γ
  · let L := cut H τ
    let U := Tiles.width L
    let A := active H τ
    have hl := cut_lower hH ht'
    have hh := cut_upper hH ht
    have hu : ∀ i, 0 < U i := Tiles.width_pos hl
    have huv : ∀ i, 0 < keep A U i := fun i => hu i.val
    have hm' : volume (keep A U) ≤ volume H :=
      (keep_volume A hu).trans (volume_mono (Tiles.width_le_nat hl hh))
    have htile (b : ι → ℤ) (S : Finset (ι → ℤ)) (hse : S ⊆ E) (hS : S ⊆ sites b U) :
        (S.card : ℝ) ≤ K * volume H ^ α := by
      let c' := Grid.specialize d c A (fun i => ((b i + 1 : ℤ) : ZMod q))
      rw [← keep_card hS (cut_frozen H τ)]
      refine ((h A).bound q hq c' (keep A b) _ huv _ ?_ ?_).trans ?_
      · intro x hx
        rcases mem_image.mp hx with ⟨y, hy, rfl⟩
        exact keep_sites _ (hS hy)
      · intro x hx
        rcases mem_image.mp hx with ⟨y, hy, rfl⟩
        exact cut_strong hH hd ht ht' hgt hg.le hlarge (hS hy) (hgood y (hse hy))
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (volume_nonneg _) hm' ha) hk
    calc
      _ ≤ 3 ^ Fintype.card ι * (∏ i, sides H i / cut H τ i) * (K * volume H ^ α) :=
        Tiles.transfer hs hl hh (by positivity) htile
      _ ≤ 3 ^ Fintype.card ι * volume H ^ ((Fintype.card ι : ℝ) * τ + τ) * (K * volume H ^ α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cut_cost hH ht) (by positivity))
          (by positivity)
      _ = 3 ^ Fintype.card ι * K * volume H ^ ((Fintype.card ι : ℝ) * τ + τ + α) := by
        rw [Real.rpow_add hp _ α]
        ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hm hexp)
        (by positivity) (by positivity)
  · have hb := Real.rpow_le_rpow (by positivity) (le_of_not_ge hlarge)
      (show 0 ≤ γ⁻¹ by positivity)
    rw [Real.rpow_rpow_inv hp.le hg.ne'] at hb
    calc
      _ ≤ volume H := (Nat.cast_le.mpr (card_le_card hs)).trans_eq (sites_card _ _)
      _ ≤ C ^ γ⁻¹ := hb
      _ ≤ _ := (le_max_left _ _).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm he))

/-- The only input at this stage is the strict bound on nonempty restrictions. -/
def StrictRanges (d : ι → ℕ) : Prop :=
  ∀ A : Finset ι, A.Nonempty → ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ γ : ℝ, 0 < γ →
    ∃ K, Strict (keep A d) α γ K

theorem endpoint [Nonempty ι] (hd : ∀ i, 0 < d i) (h : StrictRanges d)
    (hc : 1 ≤ C) (he : 0 < ε) : ∃ K, Short d C ε K := by
  let δ := min ε 1
  let n : ℝ := Fintype.card ι
  have hd0 : 0 < δ := lt_min he zero_lt_one
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hde : δ ≤ ε := min_le_left _ _
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hn0 := zero_lt_one.trans_le hn
  let t := δ / (4 * n)
  have ht : 0 < t := by unfold t; positivity
  have hnt : n * t = δ / 4 := by unfold t; field_simp
  have htt := le_mul_of_one_le_left ht.le hn
  have hg : 0 < t * t / 2 := by positivity
  obtain ⟨K, hk⟩ := strict_uniform (d := d) (α := δ / 2) (γ := t * t / 2)
    (fun A hA => h A hA _ (by positivity) (by linarith) _ hg)
  refine ⟨_, short_of_strict hd hc (by positivity) he.le ht.le (by linarith) hg (by ring) ?_ hk⟩
  change n * t + t + δ / 2 ≤ ε
  linarith

theorem tiled_endpoint [Nonempty ι] (hd : ∀ i, 0 < d i) (h : StrictRanges d)
    (hc : 1 ≤ C) (he : 0 < ε) : ∃ K, Tiled d C ε K := by
  obtain ⟨K, hK⟩ := endpoint hd h hc he
  exact ⟨_, hK.tiled he.le⟩

end BoxMoments.Leading
