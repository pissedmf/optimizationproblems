import BoxMoments.Triples.Tiling
import BoxMoments.Ratio.Boundary

/-!
# The three-list bound and the sharp cases of Theorem 11.1

The loss only enters the full-volume term. The two counting inputs have
dimensions two and three. The remaining inputs enter via the two-list theorem.
-/

noncomputable section

open Finset

namespace BoxMoments.Triples

def ThreeLists (L : (Index → ℕ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (c : Index → ZMod q) (u : Index → ℤ) (H : Index → ℕ)
      (s : Index → Finset ℤ) (w : Index → ℤ → ℂ),
    (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) →
    mixed s (fun i => reciprocal (c i)) w ≤
      A * volume H ^ ε * delta H (indices c) (L (indices c)) * weightMass s w

theorem three_lists (input : Leading.StrictRanges (fun _ : Index => 1))
    (pairs : Pairing.TwoLists) : ThreeLists loss := by
  intro ε he
  obtain ⟨K,hK,hb⟩ := joint_at input pairs he
  exact ⟨27*K,one_le_mul_of_one_le_of_one_le (by norm_num) hK,
    fun _ _ c _ _ _ w hh hs => tiled hb hK he.le c hh hs w⟩

theorem from_charts (charts : ∀ d, Patch.ChartSupply d)
    (identity : Pairing.Local.Ratio.Higher)
    (two : Leading.StrictRanges (fun _ : Fin 2 => 1))
    (three : Leading.StrictRanges (fun _ : Fin 3 => 1)) : ThreeLists loss :=
  three_lists three (Pairing.Local.Ratio.two_moments charts identity two)

theorem with_star (h : ThreeLists loss) : ThreeLists lossStar := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := h ε he
  refine ⟨A,hA,?_⟩
  intro q inst c u H s w hh hs
  exact (ha q c u H s w hh hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (delta_mono _ _ (loss_le_star _))
      (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (volume_nonneg H) ε)))
        (weightMass_nonneg s w))

def SharpCases (P : (Index → ℕ) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (c : Index → ZMod q) (u : Index → ℤ) (H : Index → ℕ)
      (s : Index → Finset ℤ) (w : Index → ℤ → ℂ),
    (∀ i, 0 < H i) → (∀ i, s i ⊆ units q (u i) (H i)) → P (indices c) →
    mixed s (fun i => reciprocal (c i)) w ≤
      A * volume H ^ ε * scale (sides H) (indices c) * weightMass s w

theorem sharp (h : ThreeLists loss) :
    SharpCases (fun m => Avoidable (univ.lcm m).primeFactors (table m)) := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := h ε he
  refine ⟨A,hA,?_⟩
  intro q inst c u H s w hh hs hm
  have ht := ha q c u H s w hh hs
  rw [loss,charge_eq_one hm,delta_one] at ht
  exact ht

def deep (q : ℕ) := q.primeFactors.filter fun p => 3 ≤ q.factorization p

theorem equal_orders {m : Index → ℕ} {q : ℕ} (hm : ∀ i, m i = q) (h : (deep q).card ≤ 3) :
    Avoidable (univ.lcm m).primeFactors (table m) := by
  have he : univ.lcm m = q := by
    apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun i _ => (hm i).dvd
    · exact (hm 0).symm.dvd.trans (dvd_lcm (mem_univ _))
  rw [he]
  left
  have ht (p : ℕ) : highest (table m p) = q.factorization p := by
    apply le_antisymm (Finset.sup_le fun i _ => by rw [table,hm i])
    have hh : table m p 0 = q.factorization p := by rw [table,hm]
    exact hh.ge.trans (le_sup (mem_univ _))
  have hall (p : ℕ) : tops (table m p) = univ := eq_univ_of_forall fun i =>
    mem_tops.mpr (by rw [ht,table,hm])
  have hf (p : ℕ) : forbidden (table m p) = if 3 ≤ q.factorization p then 1 else 0 := by
    simp [forbidden,hall,ht]
  simp_rw [hf]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact Nat.lt_succ_of_le h

theorem sharp_equal (h : ThreeLists loss) :
    SharpCases (fun m => ∃ q, (∀ i, m i = q) ∧ (deep q).card ≤ 3) := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := sharp h ε he
  refine ⟨A,hA,?_⟩
  rintro q inst c u H s w hh hs ⟨Q,hQ,hp⟩
  exact ha q c u H s w hh hs (equal_orders hQ hp)

end BoxMoments.Triples

namespace BoxMoments.Triples

/-- Read the tied indices directly by divisibility by the full prime power. -/
theorem top_indices {m : Index → ℕ} (hm : ∀ i, 0 < m i) {p : ℕ} (hp : p.Prime) :
    tops (table m p) =
      univ.filter (fun i => p^((univ.lcm m).factorization p) ∣ m i) := by
  have he := table_max m hm p univ
  ext i
  rw [mem_tops,mem_filter,and_iff_right (mem_univ _),hp.pow_dvd_iff_le_factorization (hm i).ne',
    ← he,highest]
  exact ⟨fun h => h.ge,fun h => le_antisymm (le_sup (mem_univ i)) h⟩

theorem star_explicit {m : Index → ℕ} (hm : ∀ i, 0 < m i) :
    lossStar m =
      let Q := univ.lcm m
      √(√((∏ p ∈ Q.primeFactors,
        let a := Q.factorization p
        let j := (univ.filter (fun i => p^a ∣ m i)).card
        p^(if 3 ≤ a then if j = 2 then 2*a/3 else if j = 3 then a/3 else 0 else 0) : ℕ) : ℝ)) := by
  unfold lossStar paid
  dsimp only
  congr 3
  refine prod_congr rfl fun p hp => ?_
  rw [fee,top_indices hm (Nat.prime_of_mem_primeFactors hp),highest,table_max m hm p]

end BoxMoments.Triples
