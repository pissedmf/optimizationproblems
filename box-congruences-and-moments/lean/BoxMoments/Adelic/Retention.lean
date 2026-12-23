module

public import BoxMoments.Adelic.Projection

/-!
# The conductor exponents retained in Theorem 8.1

The minimum is taken over the original exponent and the thresholds at
tied levels at least as large as that exponent. Flat positive levels use
the two-thirds threshold. The exceptional primes selected for sign
alignment will keep their entire exponents.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {n : ℕ} {b : Fin n → ℕ} {u v t k : ℕ}

def TiedHigh (b : Fin n → ℕ) (t : ℕ) : Prop :=
  3 ≤ t ∧ ∃ i j, i ≠ j ∧ b i = t ∧ b j = t

def Flat (b : Fin n → ℕ) : Prop :=
  ∀ i j, 0 < b i → 0 < b j → b i = b j

open Classical in
def depth (b : Fin n → ℕ) := if Flat b then 1 else n-1

/-- The possible values in the minimum in (8.1). -/
def Candidate (b : Fin n → ℕ) (u v : ℕ) : Prop :=
  v = u ∨ ∃ t, TiedHigh b t ∧ u ≤ t ∧ v = Records.threshold (depth b) t

open Classical in
def keep (b : Fin n → ℕ) (u : ℕ) : ℕ :=
  Nat.find (show ∃ v, Candidate b u v from ⟨u, Or.inl rfl⟩)

theorem keep_spec (b : Fin n → ℕ) (u : ℕ) : Candidate b u (keep b u) := by
  classical
  exact Nat.find_spec (show ∃ v, Candidate b u v from ⟨u, Or.inl rfl⟩)

theorem keep_min (h : Candidate b u v) : keep b u ≤ v := by
  classical
  exact Nat.find_min' (show ∃ v, Candidate b u v from ⟨u, Or.inl rfl⟩) h

theorem keep_le (b : Fin n → ℕ) (u : ℕ) : keep b u ≤ u := keep_min (Or.inl rfl)

theorem keep_mono (b : Fin n → ℕ) : Monotone (keep b) := by
  intro u v h
  rcases keep_spec b v with he | ⟨t, ht, hv, he⟩
  · exact (keep_le b u).trans (h.trans he.ge)
  · exact keep_min (Or.inr ⟨t, ht, h.trans hv, he⟩)

theorem keep_eq (h : ∀ t, ¬ TiedHigh b t) (u : ℕ) : keep b u = u := by
  rcases keep_spec b u with he | ⟨t, ht, _⟩
  · exact he
  · exact (h t ht).elim

theorem threshold_half (k b : ℕ) : b ≤ 2 * Records.threshold k b := by
  have h2 : 0 < (2 : ℕ)^k := by positivity
  have hd : 0 < (2 : ℕ)^(k+1) - 1 := by rw [pow_succ]; omega
  let w := Records.threshold k b
  have h : 2^k * b ≤ (2^(k+1) - 1) * w := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  apply Nat.le_of_mul_le_mul_left _ h2
  rw [← mul_assoc, ← pow_succ]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem keep_half (b : Fin n → ℕ) (u : ℕ) : u ≤ 2 * keep b u := by
  rcases keep_spec b u with he | ⟨t, _, hu, he⟩
  · omega
  · rw [he]
    exact hu.trans (threshold_half _ _)

theorem keep_small (b : Fin n → ℕ) (hu : u ≤ 2) : keep b u = u := by
  apply le_antisymm (keep_le b u)
  rcases keep_spec b u with he | ⟨t, ht, _, he⟩
  · exact he.ge
  · have := threshold_half (depth b) t
    have := ht.1
    omega

/-- The order on the selected sign-alignment primes is unchanged. -/
def adjusted (F : Finset ℕ) (b : ℕ → Fin n → ℕ) (p : ℕ) (i : Fin n) :=
  if p ∈ F then b p i else keep (b p) (b p i)

theorem adjusted_le (F : Finset ℕ) (b : ℕ → Fin n → ℕ) (p : ℕ) (i : Fin n) :
    adjusted F b p i ≤ b p i := by
  unfold adjusted
  split
  · exact le_rfl
  · exact keep_le _ _

theorem adjusted_half (F : Finset ℕ) (b : ℕ → Fin n → ℕ) (p : ℕ) (i : Fin n) :
    b p i ≤ 2 * adjusted F b p i := by
  unfold adjusted
  split
  · omega
  · exact keep_half _ _

theorem depth_bound {J : Finset (Fin n)} {i j : Fin n} (hi : i ∈ J)
    (hj : j ∈ J) (hn : i ≠ j) (ht : b i = b j) (r : ℕ) :
    (records b r J).card ≤ depth b := by
  classical
  unfold depth
  split_ifs with h
  · refine card_records_flat r ?_
    intro k hk
    by_cases h0 : b k = 0
    · exact Or.inl h0
    obtain ⟨l, _, hl⟩ := exists_mem_eq_sup J ⟨i, hi⟩ b
    have hle : b k ≤ b l := (le_sup hk).trans hl.le
    exact Or.inr ((h k l (by omega) (by omega)).trans hl.symm)
  · have hc : J.card ≤ n := by simpa using card_le_univ J
    have := card_records_tied r hi hj hn ht
    omega

variable {p a r : ℕ} {c : Fin n → ZMod (p^a)} {J : Finset (Fin n)} {x : Fin n → ℤ}

/-- Either there is no loss, or the maximum is tied above level two and
the numerical threshold for that level has been reached. -/
theorem precision_cases (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod (p^a))) (hr : r = exponent p (part c J x)) :
    J.sup b ≤ precision b r J ∨
      (TiedHigh b (J.sup b) ∧ Records.threshold (depth b) (J.sup b) ≤ precision b r J) := by
  by_cases h : J.sup b ≤ r
  · exact Or.inl (h.trans (le_max_left _ _))
  have he : p^r • part c J x = 0 := by
    rw [hr, ← (exponent_spec hp _).2, addOrderOf_nsmul_eq_zero]
  obtain ⟨i, hi, j, hj, hn, h1, h2⟩ := tied hp ho hu he (lt_of_not_ge h)
  have ht := threshold_le (le_of_not_ge h) (depth_bound hi hj hn (h1.trans h2.symm) r)
  by_cases hl : J.sup b ≤ 2
  · exact Or.inl ((Records.threshold_small _ hl).trans ht)
  · exact Or.inr ⟨⟨by omega, i, j, hn, h1, h2⟩, ht⟩

theorem keep_precision (hp : p.Prime) (ho : ∀ i, addOrderOf (c i) = p^(b i))
    (hu : ∀ i, IsUnit (x i : ZMod (p^a))) (J : Finset (Fin n)) :
    J.sup (fun i => keep b (b i)) ≤ precision b (exponent p (part c J x)) J := by
  rcases precision_cases (J := J) hp ho hu rfl with h | ⟨ht, hl⟩
  · exact (Finset.sup_le fun i hi => (keep_le b _).trans (le_sup hi)).trans h
  · exact Finset.sup_le fun i hi => (keep_min (Or.inr ⟨_, ht, le_sup hi, rfl⟩)).trans hl

end BoxMoments.Adelic
