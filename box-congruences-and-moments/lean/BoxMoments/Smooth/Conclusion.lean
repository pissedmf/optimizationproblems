module

public import BoxMoments.Smooth.Height
public import BoxMoments.Moments.Three
public import BoxMoments.Widths.Conclusion

/-!
# From the incidence height and the strict counts to the moment bounds
-/

@[expose] public section

noncomputable section

open BoxMoments.Asymptotic BoxMoments.Patch

namespace BoxMoments.Smooth

/-- Only the two-variable rectangular instances of the path estimate. -/
def PlaneRanges : Prop :=
  ∀ D : ℕ, 0 < D → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ A : ℝ, Path.Strict (square D) (Path.cutoff (square D) ε) (ε/2) (ε/4) A

theorem plane_count (h : PlaneRanges) : PlaneCount := by
  intro D hd ε he
  let δ := min ε 1
  have hδ : 0 < δ := lt_min he zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  obtain ⟨A,ha⟩ := h D hd δ hδ hδ'
  have hs := (Path.endpoint hδ hδ' ha).1
  refine ⟨Path.cutoff (square D) δ,_,hs.nonneg,fun q hq f a H hH hf E he' hg => ?_⟩
  exact (hs.bound q hq f a H hH hf E he' hg).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (volume_ge_one hH) (min_le_left _ _)) hs.nonneg)

/-- Lemma 9.1 with uniform exponents for every sufficiently large modulus.
All heights are for the coordinates after subtracting the translations. -/
theorem rational_parameters {d : ℕ} (h : PlaneRanges) (hv : IncidenceHeight d)
    {γ α : ℝ} (hg : 0 < γ) (ha : 0 < α) :
    ∃ C A N₀ : ℕ, ∀ B : Problem, N₀ ≤ B.N → B.Valid d γ → (B.N:ℝ)^α ≤ B.E.card →
      Found B.shifted C (B.N^A) ((B.N:ℝ)^(α/2)) := by
  obtain ⟨D,N₀,hd⟩ := support hv γ hg
  obtain ⟨C,A,N₁,hu⟩ := uniform (plane_count h) D ha
  refine ⟨C,A,max N₀ N₁,fun B hn hb he => ?_⟩
  exact hu B.N (by omega) _ _ hb.left hb.right (B.area hb hg) _ (B.shifted_box hb)
    (hd B (by omega) hb) (by rwa [B.shifted_card])

theorem chart {d : ℕ} (hp : PlaneRanges) (h : IncidenceHeight d) : ChartSupply d :=
  Patch.charts (plane_count hp) (support h)

theorem patches {d : ℕ} (hp : PlaneRanges) (h : IncidenceHeight d) : IntegralSupply d :=
  integral_patches (chart hp h)

theorem values {b c : ℕ} (hbc : b.Coprime c) (hp : PlaneRanges)
    (h : IncidenceHeight (max b c)) : FewValues b c :=
  values_of_charts hbc (chart hp h)

theorem two_lists (hp : PlaneRanges) (h : ∀ d, IncidenceHeight d)
    (two : Leading.StrictRanges (fun _ : Fin 2 => 1)) : Pairing.TwoLists :=
  Divisors.two_moments (fun d => chart hp (h d)) two

theorem three_lists (hp : PlaneRanges) (h : ∀ d, IncidenceHeight d)
    (two : Leading.StrictRanges (fun _ : Fin 2 => 1))
    (three : Leading.StrictRanges (fun _ : Fin 3 => 1)) : Triples.ThreeLists Triples.loss :=
  Triples.three_lists three (two_lists hp h two)

theorem widths {ε : ℝ} (hp : PlaneRanges) (h : ∀ d, IncidenceHeight d)
    (two : Widths.Ranges 2) (three : Widths.Ranges 3) (four : Widths.Ranges 4)
    (he : 0 < ε) : ∃ A, 1 ≤ A ∧ Widths.Endpoint ε A :=
  Widths.endpoint three four (two_lists hp h two) he

end BoxMoments.Smooth
