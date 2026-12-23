module

public import BoxMoments.Analysis.Cross

/-!
# Weighted profiles on overlapping finite covers

Choose a single witness for each point and enlarge the resulting disjoint
pieces after taking absolute values. Multiplicities in the cover are harmless.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β ι : Type*} [Fintype β] [DecidableEq β]
  {s t : Finset α} (z : α → β) (w : α → ℂ)

def profNorm (s : Finset α) (z : α → β) (w : α → ℂ) :=
  twoNorm univ (profile s z (absolute w))

theorem profNorm_nonneg (s : Finset α) : 0 ≤ profNorm s z w := twoNorm_nonneg _ _

theorem profNorm_mono (h : s ⊆ t) : profNorm s z w ≤ profNorm t z w := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_profile_absolute,norm_profile_absolute]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun _ _ _ => norm_nonneg _

theorem profNorm_count {B : ℝ} (hb : 1 ≤ B)
    (hc : ∀ u, ((fibre s z u).card : ℝ) ≤ B) (hs : s ⊆ t) :
    profNorm s z w ≤ B * twoNorm t w := by
  refine (profile_norm_bound _ _ _ (zero_le_one.trans hb) hc).trans ?_
  have hB := zero_le_one.trans hb
  have he : √B ≤ B := (Real.sqrt_le_iff.mpr ⟨hB,by nlinarith⟩)
  refine mul_le_mul he ?_ (twoNorm_nonneg _ _) hB
  unfold twoNorm
  rw [mass_absolute]
  exact Real.sqrt_le_sqrt (mass_mono hs w)

variable [DecidableEq α]

theorem profNorm_cover {t : Finset ι} {f : ι → Finset α} (h : s ⊆ t.biUnion f) :
    profNorm s z w ≤ ∑ i ∈ t, profNorm (f i) z w := by
  classical
  by_cases hs : s.Nonempty
  · have hw (x : α) (hx : x ∈ s) : ∃ i ∈ t, x ∈ f i := mem_biUnion.mp (h hx)
    have : Nonempty ι := ⟨(hw _ hs.choose_spec).choose⟩
    choose! l hl hh using hw
    refine (twoNorm_split univ s z l t hl (absolute w)).trans ?_
    exact sum_le_sum fun i _ => profNorm_mono z w fun x hx => by
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact he ▸ hh x hx
  · rw [not_nonempty_iff_eq_empty.mp hs]
    refine le_trans (le_of_eq ?_) (sum_nonneg fun i _ => profNorm_nonneg z w (f i))
    simp [profNorm,twoNorm,mass,profile,fibre]

theorem profNorm_union (s t : Finset α) :
    profNorm (s ∪ t) z w ≤ profNorm s z w + profNorm t z w := by
  let f := fun b : Bool => if b then s else t
  have h : s ∪ t ⊆ ({true,false} : Finset Bool).biUnion f := by simp [f]
  simpa [f] using profNorm_cover z w h

theorem profNorm_remainder {t : Finset ι} {f : ι → Finset α} {r : Finset α}
    (h : s ⊆ r ∪ t.biUnion f) :
    profNorm s z w ≤ profNorm r z w + ∑ i ∈ t, profNorm (f i) z w :=
  (profNorm_mono z w h).trans ((profNorm_union z w _ _).trans
    (add_le_add le_rfl (profNorm_cover z w (Subset.refl _))))

end BoxMoments
