module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Positivity

/-!
# Exact finite length allocation

This is a constructive variant of the compactness argument in Lemma 8.4.
Raise one coordinate at a time by the least remaining multiplicative
slack. A tight set stays tight throughout, and the union of two tight
sets is tight by multiplicative submodularity.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {ι : Type*}

/-- Product of the side lengths indexed by J. -/
def vol (H : ι → ℝ) (J : Finset ι) : ℝ := ∏ i ∈ J, H i

@[simp] theorem vol_empty (H : ι → ℝ) : vol H ∅ = 1 := prod_empty

@[simp] theorem vol_singleton (H : ι → ℝ) (i : ι) : vol H {i} = H i := prod_singleton _ _

theorem vol_one_le {H : ι → ℝ} (h : ∀ i, 1 ≤ H i) (J : Finset ι) : 1 ≤ vol H J :=
  one_le_prod₀ fun i _ => h i

theorem vol_pos {H : ι → ℝ} (h : ∀ i, 0 < H i) (J : Finset ι) : 0 < vol H J :=
  prod_pos fun i _ => h i

theorem vol_mono {H : ι → ℝ} (h : ∀ i, 1 ≤ H i) {J K : Finset ι} (hjk : J ⊆ K) :
    vol H J ≤ vol H K :=
  prod_le_prod_of_subset_of_one_le₀ hjk (fun i _ => zero_le_one.trans (h i)) (fun i _ _ => h i)

/-- Multiplicatively submodular capacity with normalized empty set. -/
structure Capacity [DecidableEq ι] (r : Finset ι → ℝ) : Prop where
  empty : r ∅ = 1
  unit : ∀ J, 1 ≤ r J
  submodular : ∀ J K, r (J ∪ K) * r (J ∩ K) ≤ r J * r K

/-- Admissible lengths for a box and a prescribed subset capacity. -/
structure Feasible (H : ι → ℝ) (r : Finset ι → ℝ) (L : ι → ℝ) : Prop where
  lower : ∀ i, 1 ≤ L i
  upper : ∀ i, L i ≤ H i
  subset : ∀ J, vol L J ≤ r J

variable {H L : ι → ℝ} {r : Finset ι → ℝ}

theorem Feasible.pos (h : Feasible H r L) (i : ι) : 0 < L i :=
  zero_lt_one.trans_le (h.lower i)

theorem Feasible.cost_ge (h : Feasible H r L) (J : Finset ι) :
    vol H J / r J ≤ vol (fun i => H i / L i) J := by
  unfold vol
  rw [prod_div_distrib]
  exact div_le_div_of_nonneg_left
    (prod_nonneg fun i _ => (h.pos i).le.trans (h.upper i)) (vol_pos h.pos J) (h.subset J)

variable [DecidableEq ι]

theorem tight_union (hr : Capacity r) (hf : Feasible H r L)
    {J K : Finset ι} (hJ : vol L J = r J) (hK : vol L K = r K) :
    vol L (J ∪ K) = r (J ∪ K) := by
  refine le_antisymm (hf.subset _) ?_
  apply le_of_mul_le_mul_right _ (vol_pos hf.pos (J ∩ K))
  calc
    _ ≤ r (J ∪ K) * r (J ∩ K) := mul_le_mul_of_nonneg_left (hf.subset _)
      (zero_le_one.trans (hr.unit _))
    _ ≤ r J * r K := hr.submodular J K
    _ = _ := by rw [← hJ, ← hK]; exact prod_union_inter.symm

variable [Fintype ι]

/-- Increase the specified coordinate until it reaches its cap or a set
containing it becomes tight. -/
theorem fill_one (hf : Feasible H r L) (i : ι) :
    ∃ L' : ι → ℝ, Feasible H r L' ∧ (∀ j, j ≠ i → L' j = L j) ∧
      (L' i = H i ∨ ∃ J, i ∈ J ∧ vol L' J = r J) := by
  let sets := (univ : Finset (Finset ι)).filter (fun J => i ∈ J)
  let slack (J : Finset ι) := r J / vol L J
  let bounds := insert (H i / L i) (sets.image slack)
  have hne : bounds.Nonempty := ⟨_, mem_insert_self _ _⟩
  let b := bounds.min' hne
  have hb : 1 ≤ b := by
    apply le_min'
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (one_le_div (hf.pos _)).mpr (hf.upper _)
    · rcases mem_image.mp hy with ⟨J, _, rfl⟩
      exact (one_le_div (vol_pos hf.pos J)).mpr (hf.subset _)
  have hbi : b ≤ H i / L i := min'_le _ _ (mem_insert_self _ _)
  have hbJ (J : Finset ι) (hi : i ∈ J) : b ≤ slack J := by
    apply min'_le
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
  let L' (j : ι) := L j * (if j = i then b else 1)
  have eq (J : Finset ι) : vol L' J = vol L J * if i ∈ J then b else 1 := by
    unfold vol L'
    rw [prod_mul_distrib, prod_ite_eq' J i (fun _ => b)]
  have keep (j : ι) (hj : j ≠ i) : L' j = L j := by simp [L', hj]
  refine ⟨L', ⟨?_, ?_, ?_⟩, keep, ?_⟩
  · intro j
    apply one_le_mul_of_one_le_of_one_le (hf.lower _)
    split <;> first | exact hb | exact le_rfl
  · intro j
    by_cases hij : j = i
    · subst j
      simpa [L', mul_comm] using (le_div_iff₀ (hf.pos i)).mp hbi
    · rw [keep j hij]
      exact hf.upper _
  · intro J
    rw [eq]
    split_ifs with hi
    · rw [mul_comm]
      exact (le_div_iff₀ (vol_pos hf.pos J)).mp (hbJ J hi)
    · simpa only [mul_one] using hf.subset J
  · have hmem : b ∈ bounds := min'_mem _ _
    rcases mem_insert.mp hmem with e | he
    · left
      simp only [L', ite_true, e, mul_div_cancel₀ _ (hf.pos i).ne']
    · rcases mem_image.mp he with ⟨J, hj, e⟩
      have hi := (mem_filter.mp hj).2
      exact Or.inr ⟨J, hi, by rw [eq, ite_eq_left hi, ← e]; exact mul_div_cancel₀ _ (vol_pos hf.pos J).ne'⟩

/-- After processing S, every processed side outside a single tight set is full. -/
theorem fill_set (hr : Capacity r) (hH : ∀ i, 1 ≤ H i) (S : Finset ι) :
    ∃ (L : ι → ℝ) (U : Finset ι), Feasible H r L ∧ vol L U = r U ∧
      ∀ i ∈ S, i ∉ U → L i = H i := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, ∅, ⟨fun _ => le_rfl, hH, ?_⟩, by simp [hr.empty], by simp⟩
    intro J
    simpa [vol] using hr.unit J
  | @insert i S hi ih =>
    obtain ⟨L, U, hf, hU, full⟩ := ih
    by_cases hiU : i ∈ U
    · refine ⟨L, U, hf, hU, ?_⟩
      intro j hj hjU
      rcases mem_insert.mp hj with rfl | hj
      · contradiction
      exact full j hj hjU
    obtain ⟨L', hf', keep, step⟩ := fill_one hf i
    have ht : vol L' U = r U := by
      refine Eq.trans (prod_congr rfl ?_) hU
      exact fun j hj => keep _ (ne_of_mem_of_not_mem hj hiU)
    have done (j : ι) (hj : j ∈ S) (hjU : j ∉ U) : L' j = H j :=
      (keep _ (ne_of_mem_of_not_mem hj hi)).trans (full j hj hjU)
    rcases step with eq | ⟨J, hij, hJ⟩
    · refine ⟨L', U, hf', ht, ?_⟩
      intro j hj hjU
      rcases mem_insert.mp hj with rfl | hj
      · exact eq
      exact done j hj hjU
    · refine ⟨L', U ∪ J, hf', tight_union hr hf' ht hJ, ?_⟩
      intro j hj hn
      rw [mem_union, not_or] at hn
      rcases mem_insert.mp hj with rfl | hj
      · exact (hn.2 hij).elim
      exact done j hj hn.1

/-- Worst subset ratio, including the empty subset. -/
def worst (H : ι → ℝ) (r : Finset ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun J => vol H J / r J)

omit [DecidableEq ι] in
theorem subset_le_worst (H : ι → ℝ) (r : Finset ι → ℝ) (J : Finset ι) :
    vol H J / r J ≤ worst H r := le_sup' (fun K => vol H K / r K) (mem_univ J)

omit [DecidableEq ι] in
theorem worst_le {B : ℝ} : worst H r ≤ B ↔ ∀ J, vol H J / r J ≤ B := by
  simp [worst, sup'_le_iff]

omit [DecidableEq ι] in
theorem cost_optimal (hf : Feasible H r L) :
    worst H r ≤ ∏ i, H i / L i := by
  refine worst_le.mpr fun J => (hf.cost_ge J).trans ?_
  exact vol_mono (fun i => (one_le_div (hf.pos i)).mpr (hf.upper i)) (subset_univ J)

/-- Exact allocation with a witness to the dual optimum. -/
theorem allocate (hr : Capacity r) (hH : ∀ i, 1 ≤ H i) :
    ∃ (L : ι → ℝ) (U : Finset ι), Feasible H r L ∧ vol L U = r U ∧
      (∏ i, H i / L i) = worst H r := by
  obtain ⟨L, U, hf, hU, hfull⟩ := fill_set hr hH univ
  refine ⟨L, U, hf, hU, le_antisymm ?_ (cost_optimal hf)⟩
  calc
    _ = ∏ i ∈ U, H i / L i := by
      refine (prod_subset (subset_univ U) fun i hi hni => ?_).symm
      rw [← hfull i hi hni, div_self (hf.pos i).ne']
    _ = vol H U / r U := by rw [prod_div_distrib, ← hU]; rfl
    _ ≤ _ := subset_le_worst _ _ U

end BoxMoments
