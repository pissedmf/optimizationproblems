module

public import ModularHyperbolas.Support
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Avoiding a polynomial exception on a product

The finite argument of Lemma 4.2, once the exceptional polynomial is known
to be nonzero somewhere on the fibre and nonconcentration is available.
We can require distinct sites without first partitioning the available sets.
-/

@[expose] public section

namespace ModularHyperbolas.Support

open MvPolynomial

variable {K σ ι κ : Type*} [Field K]

/-- The finite, one-degree version of the nonconcentration estimate in Lemma 4.1.
All subsets of `S` on which a degree-`b` polynomial vanishes have cardinality
at most `B`, unless the polynomial is identically zero on `V`. -/
def SparseZeros (S : Finset (σ → K)) (V : Set (σ → K)) (b B : ℕ) : Prop :=
  ∀ f : MvPolynomial σ K, f.totalDegree ≤ b → (∃ v ∈ V, eval v f ≠ 0) →
    ∀ T ⊆ S, (∀ x ∈ T, eval x f = 0) → T.card ≤ B

/-- Choose distinct sites avoiding one polynomial exception, with independent
site sets for different blocks. In each block `B` sites may be lost to the
zero set and at most `card ι - 1` to earlier choices. -/
theorem distinct_sites [Fintype ι] {b B : ℕ}
    (S : ι → Finset (σ → K)) (V : ι → Set (σ → K))
    (hnc : ∀ i, SparseZeros (S i) (V i) b B)
    (hsize : ∀ i, B + Fintype.card ι ≤ (S i).card)
    (P : MvPolynomial (ι × σ) K) (hdeg : P.totalDegree ≤ b)
    (v : ι → σ → K) (hv : ∀ i, v i ∈ V i) (hne : eval (Function.uncurry v) P ≠ 0) :
    ∃ x : ι → σ → K, (∀ i, x i ∈ S i) ∧ Function.Injective x ∧
      eval (Function.uncurry x) P ≠ 0 := by
  classical
  have step (T : Finset ι) :
      ∃ x : ι → σ → K, (∀ i ∈ T, x i ∈ S i) ∧ (∀ i ∉ T, x i = v i) ∧
        Set.InjOn x T ∧ eval (Function.uncurry x) P ≠ 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨v, by simp, by simp, by simp, hne⟩
    | @insert i T hi ih =>
      obtain ⟨x, hx, hfix, hinj, hxne⟩ := ih
      let f := slice P i x
      have he : ∃ z ∈ V i, eval z f ≠ 0 := by
        refine ⟨x i, by rw [hfix i hi]; exact hv i, ?_⟩
        simpa only [f, eval_slice, Function.update_eq_self] using hxne
      have hy : ∃ y ∈ S i \ T.image x, eval y f ≠ 0 := by
        by_contra! hz
        have hh := hnc i f ((totalDegree_slice_le _ _ _).trans hdeg) he
          (S i \ T.image x) Finset.sdiff_subset hz
        have h1 := (Finset.le_card_sdiff _ _).trans hh
        have h2 : (T.image x).card < Fintype.card ι :=
          Finset.card_image_le.trans_lt (Finset.card_lt_univ_of_notMem hi)
        have h3 := hsize i
        omega
      obtain ⟨y, hy, hyne⟩ := hy
      obtain ⟨hys, hyx⟩ := Finset.mem_sdiff.mp hy
      have hagree : Set.EqOn x (Function.update x i y) T := by
        intro j hj
        exact (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) y x).symm
      refine ⟨Function.update x i y, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [Function.update_self] using hys
        · rw [← hagree hj]
          exact hx j hj
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact hfix j hj.2
      · rw [Finset.coe_insert, Set.injOn_insert (show i ∉ (↑T : Set ι) from hi)]
        refine ⟨hinj.congr hagree, ?_⟩
        rintro ⟨j, hj, hjy⟩
        rw [← hagree hj, Function.update_self] at hjy
        exact hyx (Finset.mem_image.mpr ⟨j, hj, hjy⟩)
      · rwa [← eval_slice]
  obtain ⟨x, hx, _, hinj, hp⟩ := step Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ _), fun _ _ h =>
    hinj (Finset.mem_univ _) (Finset.mem_univ _) h, hp⟩

/-- The finite avoidance argument of Lemma 4.2. The extra coordinates may
range over arbitrary grids, without any restriction on their positions.
The geometric input is a witness `(a, v)` on this fibre where `P` is nonzero. -/
theorem avoid_on_fibre [Fintype ι] [Finite κ] {b B : ℕ}
    (S : ι → Finset (σ → K)) (V : ι → Set (σ → K))
    (hnc : ∀ i, SparseZeros (S i) (V i) b B)
    (hsize : ∀ i, B + Fintype.card ι ≤ (S i).card)
    (grid : κ → Finset K) (hgrid : ∀ j, b < (grid j).card)
    (P : MvPolynomial (κ ⊕ (ι × σ)) K) (hdeg : P.totalDegree ≤ b)
    (a : κ → K) (v : ι → σ → K) (hv : ∀ i, v i ∈ V i)
    (hne : eval (Sum.elim a (Function.uncurry v)) P ≠ 0) :
    ∃ c : κ → K, (∀ j, c j ∈ grid j) ∧
      ∃ x : ι → σ → K, (∀ i, x i ∈ S i) ∧ Function.Injective x ∧
        eval (Sum.elim c (Function.uncurry x)) P ≠ 0 := by
  let g : κ ⊕ (ι × σ) → MvPolynomial κ K := Sum.elim X (C ∘ Function.uncurry v)
  have heval (c : κ → K) : eval c (aeval g P) =
      eval (Sum.elim c (Function.uncurry v)) P := by
    rw [eval_aeval]
    congr 2
    funext i
    cases i <;> simp [g]
  have hg : (aeval g P).totalDegree ≤ b := by
    refine (totalDegree_aeval_le _ _ ?_).trans hdeg
    rintro (i | i) <;> simp [g]
  have hg' : ∃ c : κ → K, (∀ j, c j ∈ grid j) ∧
      eval (Sum.elim c (Function.uncurry v)) P ≠ 0 := by
    by_contra! h
    have hz := eq_zero_of_grid (aeval g P) grid
      (fun i => ((degreeOf_le_totalDegree _ i).trans hg).trans_lt (hgrid i))
      (fun c hc => (heval c).trans (h c hc))
    exact hne (by rw [← heval, hz, map_zero])
  obtain ⟨c, hc, hcv⟩ := hg'
  let f : κ ⊕ (ι × σ) → MvPolynomial (ι × σ) K := Sum.elim (C ∘ c) X
  have hf : (aeval f P).totalDegree ≤ b := by
    refine (totalDegree_aeval_le _ _ ?_).trans hdeg
    rintro (i | i) <;> simp [f]
  have hfeval (y : ι × σ → K) : eval y (aeval f P) = eval (Sum.elim c y) P := by
    rw [eval_aeval]
    congr 2
    funext i
    cases i <;> simp [f]
  rw [← hfeval] at hcv
  obtain ⟨x, hx, hinj, hz⟩ := distinct_sites S V hnc hsize _ hf v hv hcv
  rw [hfeval] at hz
  exact ⟨c, hc, x, hx, hinj, hz⟩


open Filter

/-- A power-size block contains enough sites to discard both a subpower
exception and a fixed number of previously chosen sites. -/
theorem eventually_size_gap {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {α : ℝ} (hα : 0 < α) (r : ℕ) :
    ∀ᶠ j in atTop, ⌊(M j : ℝ) ^ (α / 2)⌋₊ + r ≤ ⌊(M j : ℝ) ^ α⌋₊ := by
  have ht : Tendsto (fun j => (M j : ℝ) ^ (α / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hα)).comp (tendsto_natCast_atTop_atTop.comp hM)
  filter_upwards [ht.eventually (eventually_ge_atTop ((r : ℝ) + 1))] with j hj
  apply Nat.le_floor
  rw [Nat.cast_add]
  have h1 : (M j : ℝ) ^ (α / 2) * (M j : ℝ) ^ (α / 2) = (M j : ℝ) ^ α := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (half_pos hα).le (half_pos hα).le,
      add_halves]
  rw [← h1]
  have h2 : 0 ≤ (M j : ℝ) ^ (α / 2) := by positivity
  nlinarith [Nat.floor_le h2, mul_le_mul_of_nonneg_right hj h2, Nat.cast_nonneg (α := ℝ) r]

/-- Sequence form of the avoidance argument in §§4 and 10. At all large
indices, every system of residue classes admits small nonnegative lifts and
distinct sites outside the exception. The polynomial is allowed to vary in
the sequence, as after specialization of a fixed polynomial over the base. -/
theorem eventually_avoid_lifts [CharZero K] [Fintype ι] [Finite κ] {b : ℕ}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {α : ℝ} (hα : 0 < α)
    (S : ℕ → ι → Finset (σ → K)) (V : ℕ → ι → Set (σ → K))
    (hnc : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ i, SparseZeros (S j i) (V j i) b ⌊(M j : ℝ) ^ ε⌋₊)
    (hsize : ∀ᶠ j in atTop, ∀ i, (M j : ℝ) ^ α ≤ (S j i).card)
    (P : ℕ → MvPolynomial (κ ⊕ (ι × σ)) K)
    (hdeg : ∀ᶠ j in atTop, (P j).totalDegree ≤ b)
    (hne : ∀ᶠ j in atTop, ∃ (a : κ → K) (v : ι → σ → K),
      (∀ i, v i ∈ V j i) ∧ eval (Sum.elim a (Function.uncurry v)) (P j) ≠ 0) :
    ∀ᶠ j in atTop, ∀ q : ℕ, 0 < q → ∀ c : κ → ZMod q,
      ∃ a : κ → ℕ, (∀ i, a i < (b + 1) * q) ∧ (∀ i, (a i : ZMod q) = c i) ∧
        ∃ x : ι → σ → K, (∀ i, x i ∈ S j i) ∧ Function.Injective x ∧
          eval (Sum.elim (fun i => (a i : K)) (Function.uncurry x)) (P j) ≠ 0 := by
  classical
  filter_upwards [hnc _ (half_pos hα), hsize, hdeg, hne,
    eventually_size_gap hM hα (Fintype.card ι)] with j hn hs hd he hgap
  intro q hq c
  let : NeZero q := ⟨hq.ne'⟩
  let lift (i : κ) (k : ℕ) := (c i).val + k * q
  let grid (i : κ) := (Finset.range (b + 1)).image (fun k => (lift i k : K))
  have hgrid (i : κ) : b < (grid i).card := by
    have hinj : Function.Injective (fun k => (lift i k : K)) := by
      intro k l h
      exact Nat.mul_right_cancel hq (Nat.add_left_cancel (Nat.cast_injective (R := K) h))
    unfold grid
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨a, v, hv, h⟩ := he
  obtain ⟨u, hu, x, hx, hinj, hu'⟩ := avoid_on_fibre (S j) (V j) hn
    (fun i => hgap.trans (Nat.floor_le_of_le (hs i))) grid hgrid _ hd a v hv h
  choose k hk heq using fun i => Finset.mem_image.mp (hu i)
  refine ⟨fun i => lift i (k i), ?_, ?_, x, hx, hinj, ?_⟩
  · intro i
    rw [Nat.add_mul, one_mul, add_comm (b * q)]
    exact Nat.add_lt_add_of_lt_of_le (ZMod.val_lt _)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk i))))
  · intro i
    simp [lift]
  · rwa [show (fun i => (lift i (k i) : K)) = u from funext heq]

end ModularHyperbolas.Support
