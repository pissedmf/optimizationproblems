module

public import BoxMoments.Support.Ideal

/-!
# The dimension drop

Choose the last threshold at which the height of the prime of
relations has kept up with the number of steps. At the next threshold
there can be no further equation on a relatively large subset.
-/

@[expose] public section

noncomputable section

open Filter Finset

namespace BoxMoments.Support

open Asymptotic

variable {A ι K : Type*} [Field K] {E T : GroupOf A} {S : Scale}

/-- The same ideal of relations survives a power loss in size. -/
structure Stable (S : Scale) {E : GroupOf A} (R : Reading E ι K)
    (T : GroupOf A) (t β : ℝ) : Prop where
  subset : Within T E
  nonneg : 0 ≤ t
  many : Many S (t+β) T
  prime : (R.relations T).IsPrime
  keep : ∀ V, Within V T → Many S t V → R.relations V = R.relations T

variable [Nonempty A] [Fintype ι]

/-- Quantitative selection without bounds for degrees of intersections. -/
theorem minimal (R : Reading E ι K) {α β : ℝ} (h : Many S α E)
    (hb : 0 ≤ β) (hα : Fintype.card ι * β ≤ α) :
    ∃ t T, Stable S R T t β := by
  classical
  let n := Fintype.card ι
  let f (k : ℕ) := α - k * β
  have hf (k : ℕ) (hk : k ≤ n) : 0 ≤ f k := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb).trans hα)
  let P (k : ℕ) := ∃ T, Within T E ∧ Many S (f k) T ∧
    (R.relations T).IsPrime ∧ (k : ℕ∞) ≤ (R.relations T).height
  have h0 : P 0 := by
    obtain ⟨V,hv,hm,hp⟩ := R.prime_piece h (.refl E)
    exact ⟨V,hv,by simpa [f] using hm,hp,by simp⟩
  let k := Nat.findGreatest P n
  obtain ⟨T,ht,hm,hp,hk⟩ := Nat.findGreatest_spec (Nat.zero_le n) h0
  have hl : k+1 ≤ n := R.dim_bound hm (hf k (Nat.findGreatest_le n)) ht hp hk
  have he : f (k+1) + β = f k := by simp only [f,Nat.cast_add,Nat.cast_one]; ring
  refine ⟨f (k+1),T,ht,hf _ hl,he.symm ▸ hm,hp,?_⟩
  intro V hv hu
  refine le_antisymm ?_ (R.reverse hv)
  by_contra hn
  obtain ⟨W,hw,hw',hw''⟩ := R.prime_piece hu (hv.trans ht)
  have hs : R.relations T < R.relations W :=
    (lt_of_le_not_ge (R.reverse hv) hn).trans_le (R.reverse hw)
  have hh : P (k+1) := by
    refine ⟨W,hw.trans (hv.trans ht),hw',hw'',?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left hk 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hs)
  exact (Nat.lt_irrefl k) (Nat.le_findGreatest hl hh)

/-- Use the spacing in Section 5. A class modulo a prime of size
M^(α/(2n²)) costs an exponent α/(2n), leaving a strict margin. -/
theorem room (R : Reading E ι K) {α : ℝ} (ha : 0 < α) (h : Many S α E)
    (hn : 0 < Fintype.card ι) :
    ∃ t T, Stable S R T t (α / Fintype.card ι) ∧
      (Fintype.card ι : ℝ) * (α / (2 * Fintype.card ι ^ 2)) < α / Fintype.card ι := by
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  obtain ⟨t,T,hT⟩ := minimal R h (β := α / Fintype.card ι) (by positivity)
    (by rw [mul_div_cancel₀ _ hn'.ne'])
  refine ⟨t,T,hT,?_⟩
  field_simp
  linarith

end BoxMoments.Support
