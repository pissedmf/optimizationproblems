module

public import BoxMoments.Moments.PrimeZeros
public import BoxMoments.Polynomial.Normalize

/-!
# Mixed moments over a prime field

This proof of the last theorem of §6 uses the sign selection from §7 in
place of the minimal zero-block decomposition. The auxiliary counting
assumption is the strict polynomial-path estimate on one fixed rectangle.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Fraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p K : ℕ} [Fact p.Prime] {d H : ι → ℕ} {a : ι → ℤ} {s : ι → Finset ℤ}
  {L : ι → ℝ} {ε A : ℝ}

theorem Data.normalized_bound (f : Data p d)
    (h : Path.Tiled (Grid.rect d) K ε A) (he : 0 ≤ ε)
    (hl : ∀ i, 1 ≤ L i) (hh : ∀ i, L i ≤ sides H i) (hf : budget d L univ ≤ p)
    (hs : ∀ i, s i ⊆ interval (a i) (H i)) (hH : ∀ i, H i ≤ p)
    (w : ι → ℤ → ℂ) (hw : ∀ i, ∀ x ∈ s i, (f.Q i).eval (x : ZMod p) = 0 → w i x = 0) :
    mixed s f.eval w ≤
      RationalData.rationalCost d A * (volume H ^ ε * ∏ i, sides H i / L i) * weightMass s w := by
  let t (i : ι) := (s i).filter (fun x : ℤ => (f.Q i).eval (x : ZMod p) ≠ 0)
  have ht (i : ι) : t i ⊆ s i := filter_subset _ _
  have hz (i : ι) (x : ℤ) (hx : x ∈ s i) (hx' : x ∉ t i) : w i x = 0 :=
    hw i x hx (by_contra fun hu => hx' (mem_filter.mpr ⟨hx, hu⟩))
  have hu (i : ι) (x : ℤ) (hx : x ∈ t i) : (f.Q i).eval (x : ZMod p) ≠ 0 :=
    (mem_filter.mp hx).2
  have hs' (i : ι) : ∃ c, ∀ x ∈ t i, f.eval i x = f.normalize.phase (fun _ => 1) i x + c :=
    ⟨_, fun x hx => f.shift i x (hu i x hx)⟩
  rw [mixed_zero_outside ht hz, weightMass_zero_outside ht hz, mixed_shift hs' w]
  exact f.normalize.proper_moment f.bound h he hl hh hf (fun i => (ht i).trans (hs i)) hH
    (fun i x hx => isUnit_iff_ne_zero.mpr (regular _ (f.nz i) _ (hu i x hx)))
    (fun i => nonzero _ _ (f.nz i) (f.nonconstant i)) w

/-- One constant works for all primes, shifts, lengths, coefficients, supports
and complex weights, with the optimum taken over real feasible lengths. -/
theorem prime_field (he : 0 < ε) (he' : ε ≤ 1)
    (h : Path.Strict (Grid.rect d) (Path.cutoff (Grid.rect d) ε) (ε/2) (ε/4) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (f : Data p d)
      (a : ι → ℤ) (H : ι → ℕ) (s : ι → Finset ℤ) (w : ι → ℤ → ℂ),
      (∀ i, s i ⊆ interval (a i) (H i)) → (∀ i, H i ≤ p) →
      (∀ i, ∀ x ∈ s i, (f.Q i).eval (x : ZMod p) = 0 → w i x = 0) →
      ∀ L, (∀ i, 1 ≤ L i) → (∀ i, L i ≤ sides H i) → budget d L univ ≤ p →
      (∑ u, ∏ i, ‖wave (s i) (f.eval i) (w i) u‖ ^ 2) ≤
        p * C * volume H ^ ε * weightMass s w * ∏ i, sides H i / L i := by
  have ht := (Path.endpoint he he' h).2
  refine ⟨RationalData.rationalCost d (3 ^ Fintype.card ι * (3 ^ Fintype.card ι * A)),
    mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (zero_le_one.trans (Orientation.loss_ge_one.trans (le_max_left _ _))), ?_⟩
  intro p inst f a H s w hs hH hw L hl hh hf
  have hm := f.normalized_bound ht he.le hl hh hf hs hH w hw
  rw [mixed_eq, div_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos : (0:ℝ) < p)] at hm
  exact hm.trans_eq (by ring)

end BoxMoments.Fraction
