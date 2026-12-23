module

public import ModularHyperbolas.Counting
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Evaluation on products and extraction of a single-site equation

We prove the polynomial restriction argument in §2.5 by specializing one block
at a time. For the final step of §3 the exceptional polynomial is an input.
Its construction by the height inequality and birational geometry lies outside
these results.
-/

@[expose] public section

namespace ModularHyperbolas.Support

open MvPolynomial

variable {K σ τ ι κ : Type*}

/-- Substitution of affine linear polynomials does not raise total degree. -/
theorem totalDegree_aeval_le [CommSemiring K] (P : MvPolynomial σ K) (f : σ → MvPolynomial τ K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_one _))

theorem eval_aeval [CommSemiring K] (P : MvPolynomial σ K) (f : σ → MvPolynomial τ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  exact comp_aeval_apply f (aeval x) P

variable [Field K]

/-- A grid with more elements than the degree in each variable detects zero. -/
theorem eq_zero_of_grid [Finite σ] (P : MvPolynomial σ K) (grid : σ → Finset K)
    (hsize : ∀ i, P.degreeOf i < (grid i).card)
    (hzero : ∀ c, (∀ i, c i ∈ grid i) → eval c P = 0) : P = 0 := by
  by_contra hP
  obtain ⟨d, hd, heq⟩ :=
    P.support.exists_mem_eq_sup (support_nonempty.mpr hP) (fun d => d.degree)
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P d
    (mem_support_iff.mp hd) heq grid (fun i => (monomial_le_degreeOf i hd).trans_lt (hsize i))
  exact hne (hzero x hx)

/-- Fix the values of all blocks except block `i`. -/
noncomputable def slice [DecidableEq ι] (P : MvPolynomial (ι × σ) K) (i : ι)
    (x : ι → σ → K) : MvPolynomial σ K :=
  aeval (fun j : ι × σ => if j.1 = i then X j.2 else C (x j.1 j.2)) P

theorem eval_slice [DecidableEq ι] (P : MvPolynomial (ι × σ) K) (i : ι)
    (x : ι → σ → K) (y : σ → K) :
    eval y (slice P i x) = eval (Function.uncurry (Function.update x i y)) P := by
  rw [slice, eval_aeval]
  congr 2
  funext j
  change _ = Function.update x i y j.1 j.2
  rw [Function.update_apply]
  split <;> simp

theorem totalDegree_slice_le [DecidableEq ι] (P : MvPolynomial (ι × σ) K) (i : ι)
    (x : ι → σ → K) : (slice P i x).totalDegree ≤ P.totalDegree := by
  apply totalDegree_aeval_le
  intro j
  split <;> simp

/-- The restriction argument of §2.5. Each block may have its own testing set,
ambient set and slice degree. The conclusion concerns polynomial functions on
the ambient product, including restrictions to proper subsets of affine space. -/
theorem vanish_on_product [Fintype ι] [DecidableEq ι]
    (S V : ι → Set (σ → K)) (b : ι → ℕ)
    (hdet : ∀ i (f : MvPolynomial σ K), f.totalDegree ≤ b i →
      (∀ x ∈ S i, eval x f = 0) → ∀ x ∈ V i, eval x f = 0)
    (P : MvPolynomial (ι × σ) K)
    (hdeg : ∀ i x, (slice P i x).totalDegree ≤ b i)
    (hzero : ∀ x : ι → σ → K, (∀ i, x i ∈ S i) → eval (Function.uncurry x) P = 0) :
    ∀ x : ι → σ → K, (∀ i, x i ∈ V i) → eval (Function.uncurry x) P = 0 := by
  have step (T : Finset ι) : ∀ x : ι → σ → K, (∀ i ∈ T, x i ∈ V i) →
      (∀ i ∉ T, x i ∈ S i) → eval (Function.uncurry x) P = 0 := by
    induction T using Finset.induction_on with
    | empty => exact fun x _ hx => hzero x (fun i => hx i (Finset.notMem_empty i))
    | @insert i T hi ih =>
      intro x hv hs
      have h : ∀ y ∈ S i, eval y (slice P i x) = 0 := by
        intro y hy
        rw [eval_slice]
        apply ih
        · intro j hj
          have hji : j ≠ i := by rintro rfl; contradiction
          rw [Function.update_of_ne hji]
          exact hv j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa using hy
          · rw [Function.update_of_ne hji]
            exact hs j (by simp [hji, hj])
      have := hdet i _ (hdeg i x) h (x i) (hv i (Finset.mem_insert_self ..))
      simpa [eval_slice] using this
  exact fun x hx => step Finset.univ x (fun i _ => hx i) (by simp)

/-- A nonzero exceptional polynomial vanishing on a coefficient grid times all
tuples of sites yields one nonzero equation on the sites, with the same bound
on total degree. The coefficient grid may be different in each coordinate. -/
theorem support_of_repetition [Infinite K] [Finite κ] [Fintype ι] {b : ℕ}
    (S : Set (σ → K)) (grid : κ → Finset K) (hsize : ∀ i, b < (grid i).card)
    (P : MvPolynomial (κ ⊕ (ι × σ)) K) (hne : P ≠ 0) (hdeg : P.totalDegree ≤ b)
    (hvan : ∀ c : κ → K, (∀ i, c i ∈ grid i) → ∀ x : ι → σ → K, (∀ i, x i ∈ S) →
      eval (Sum.elim c (Function.uncurry x)) P = 0) :
    ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.totalDegree ≤ b ∧ ∀ x ∈ S, eval x f = 0 := by
  classical
  -- For each tuple of sites, interpolate in the coefficient variables.
  have hcoeff (x : ι → σ → K) (hx : ∀ i, x i ∈ S) (c : κ → K) :
      eval (Sum.elim c (Function.uncurry x)) P = 0 := by
    let g : κ ⊕ (ι × σ) → MvPolynomial κ K := Sum.elim X (C ∘ Function.uncurry x)
    have heval (a : κ → K) : eval a (aeval g P) =
        eval (Sum.elim a (Function.uncurry x)) P := by
      rw [eval_aeval]
      congr 2
      funext i
      cases i <;> simp [g]
    have hg : (aeval g P).totalDegree ≤ b := by
      refine (totalDegree_aeval_le _ _ ?_).trans hdeg
      rintro (i | i) <;> simp [g]
    have hz := eq_zero_of_grid (aeval g P) grid
      (fun i => ((degreeOf_le_totalDegree _ i).trans hg).trans_lt (hsize i))
      (fun a ha => (heval a).trans (hvan a ha x hx))
    rw [← heval, hz, map_zero]
  -- If each site block detects all polynomials of degree at most b, then
  -- P vanishes on the full affine space, contradicting hne.
  by_contra h
  have hdet (f : MvPolynomial σ K) (hf : f.totalDegree ≤ b)
      (hz : ∀ x ∈ S, eval x f = 0) : f = 0 := by
    by_contra hn
    exact h ⟨f, hn, hf, hz⟩
  apply hne
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  let c := v ∘ Sum.inl
  let g : κ ⊕ (ι × σ) → MvPolynomial (ι × σ) K := Sum.elim (C ∘ c) X
  have heval (y : ι × σ → K) : eval y (aeval g P) = eval (Sum.elim c y) P := by
    rw [eval_aeval]
    congr 2
    funext i
    cases i <;> simp [g]
  have hg : (aeval g P).totalDegree ≤ b := by
    refine (totalDegree_aeval_le _ _ ?_).trans hdeg
    rintro (i | i) <;> simp [g]
  have hv := vanish_on_product (fun _ : ι => S) (fun _ => Set.univ) (fun _ => b)
    (fun _ f hf hz _ _ => by rw [hdet f hf hz, map_zero]) (aeval g P)
    (fun i x => (totalDegree_slice_le _ i x).trans hg)
    (fun x hx => (heval _).trans (hcoeff x hx c))
    (Function.curry (v ∘ Sum.inr)) (fun _ => Set.mem_univ _)
  rw [heval] at hv
  have heq : Sum.elim c (Function.uncurry (Function.curry (v ∘ Sum.inr))) = v := by
    funext i
    cases i <;> rfl
  rwa [heq] at hv


/-- The one-site rational polynomial conclusion, on integer tuples. -/
def HasEquation (b : ℕ) (S : Set (σ → ℤ)) : Prop :=
  ∃ f : MvPolynomial σ ℚ, f ≠ 0 ∧ f.totalDegree ≤ b ∧
    ∀ x ∈ S, eval (fun i => (x i : ℚ)) f = 0

/-- For degree `b`, the representatives `c.val + j * q`, `0 ≤ j ≤ b`, suffice.
They are distinct, have the prescribed residue and lie below `(b+1)q`. -/
theorem support_of_lifts [Finite κ] [Fintype ι] {q b : ℕ} (hq : 0 < q)
    (S : Set (σ → ℤ)) (c : κ → ZMod q)
    (P : MvPolynomial (κ ⊕ (ι × σ)) ℚ) (hne : P ≠ 0) (hdeg : P.totalDegree ≤ b)
    (hvan : ∀ a : κ → ℕ, (∀ i, a i < (b + 1) * q) → (∀ i, (a i : ZMod q) = c i) →
      ∀ y : ι → σ → ℤ, (∀ j, y j ∈ S) →
        eval (Sum.elim (fun i => (a i : ℚ)) (fun p : ι × σ => (y p.1 p.2 : ℚ))) P = 0) :
    HasEquation b S := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let lift (i : κ) (j : ℕ) : ℕ := (c i).val + j * q
  let grid (i : κ) := (Finset.range (b + 1)).image (fun j => (lift i j : ℚ))
  have hsize (i : κ) : b < (grid i).card := by
    have hinj : Function.Injective (fun j => (lift i j : ℚ)) := by
      intro j k h
      exact Nat.mul_right_cancel hq (Nat.add_left_cancel (Nat.cast_injective (R := ℚ) h))
    unfold grid
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  let toRat (x : σ → ℤ) := fun i => (x i : ℚ)
  have hv (a : κ → ℚ) (ha : ∀ i, a i ∈ grid i)
      (x : ι → σ → ℚ) (hx : ∀ j, x j ∈ toRat '' S) :
      eval (Sum.elim a (Function.uncurry x)) P = 0 := by
    choose j hj heq using fun i => Finset.mem_image.mp (ha i)
    choose y hy hyx using hx
    have heq' : (fun i => (lift i (j i) : ℚ)) = a := funext heq
    have hyx' : (fun p : ι × σ => (y p.1 p.2 : ℚ)) = Function.uncurry x :=
      funext fun p => congrFun (hyx p.1) p.2
    rw [← heq', ← hyx']
    refine hvan _ ?_ ?_ y hy
    · intro i
      rw [Nat.add_mul, one_mul, add_comm (b * q)]
      exact Nat.add_lt_add_of_lt_of_le (ZMod.val_lt _)
        (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hj i))))
    · intro i
      simp [lift]
  obtain ⟨f, hf, hfd, hfz⟩ := support_of_repetition _ grid hsize P hne hdeg hv
  exact ⟨f, hf, hfd, fun x hx => hfz _ ⟨x, hx, rfl⟩⟩

variable {n D : ℕ}

/-- An elementary equation for a box with one short side. -/
theorem equation_of_short_side {H : Fin n → ℕ} {b : ℕ} (i : Fin n) (hi : H i ≤ b)
    {S : Set (Fin n → ℤ)} (hs : S ⊆ box 0 H) : HasEquation b S := by
  let L (a : ℕ) := (X i - C (a : ℚ) : MvPolynomial (Fin n) ℚ)
  refine ⟨∏ j ∈ Finset.Icc 1 (H i), L j, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply sub_ne_zero.mpr
    intro h
    have := congrArg MvPolynomial.totalDegree h
    simp only [totalDegree_X, totalDegree_C, one_ne_zero] at this
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.Icc 1 (H i), 1 := by
        apply Finset.sum_le_sum
        intro j _
        refine (totalDegree_sub _ _).trans ?_
        rw [totalDegree_X, totalDegree_C]
        decide
      _ ≤ b := by simpa using hi
  · intro x hx
    have hxi := hs hx i
    simp only [Pi.zero_apply, zero_add] at hxi
    rw [map_prod]
    have hm : (x i).toNat ∈ Finset.Icc 1 (H i) := by
      rw [Finset.mem_Icc]
      omega
    apply Finset.prod_eq_zero hm
    simp only [L, map_sub, eval_X, eval_C]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hxi.1.le, sub_self]


/-- Index the coefficient block by every monomial of total degree at most `D`. -/
noncomputable def exponents (n D : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le D).toFinset

@[simp]
theorem mem_exponents {d : Fin n →₀ ℕ} : d ∈ exponents n D ↔ d.degree ≤ D := by
  simp [exponents]

/-- All sites of §3 for an integral polynomial, in the untranslated box. -/
def smoothSites (q : ℕ) (H : Fin n → ℕ) (F : MvPolynomial (Fin n) ℤ) :
    Set (Fin n → ℤ) :=
  {x | x ∈ box 0 H ∧ (eval x F : ZMod q) = 0 ∧
    ∀ p : ℕ, p.Prime → p ∣ q → ∃ i, (eval x (pderiv i F) : ZMod p) ≠ 0}

/-- The geometric input to §3 after the exceptional set is cut out by a
nonzero polynomial. Its choice precedes the lift budget `B`. The additive
error may depend on `B` but is uniform in the box, modulus, equation, sites
and lifts. Only nonnegative lifts are needed. -/
def RepetitionCost (n D : ℕ) (γ : ℝ) : Prop :=
  ∀ r : ℕ, 4 * (((exponents n D).card : ℝ) + 1) < (r : ℝ) * γ →
    ∃ P : MvPolynomial (↥(exponents n D) ⊕ (Fin r × Fin n)) ℚ, P ≠ 0 ∧
      ∀ B : ℕ, 0 < B → ∃ E : ℝ, ∀ q : ℕ, 2 ≤ q →
        ∀ H : Fin n → ℕ, (∀ i, 0 < H i) → (volume H : ℝ) ≤ (q : ℝ) ^ (1 - γ) →
        ∀ F : MvPolynomial (Fin n) ℤ, F.totalDegree ≤ D →
        ∀ a : ↥(exponents n D) → ℕ, (∀ i, a i < B * q) →
          (∀ i, (a i : ZMod q) = ((F.coeff i.val : ℤ) : ZMod q)) →
        ∀ x : Fin r → Fin n → ℤ, (∀ i, x i ∈ smoothSites q H F) →
        eval (Sum.elim (fun i => (a i : ℚ)) (fun p : Fin r × Fin n => (x p.1 p.2 : ℚ))) P ≠ 0 →
          ((r : ℝ) - 1) * Real.log q ≤ (1 + γ / 4) *
            (r * Real.log (volume H) + (exponents n D).card * Real.log q) + E

/-- The saving in the coefficient of `log q` is strictly positive once the
number of repeated blocks is sufficiently large. -/
theorem cost_gap {r k γ : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hγ : γ < 1 / 2)
    (hrep : 4 * (k + 1) < r * γ) :
    0 < r - 1 - (1 + γ / 4) * (r * (1 - γ) + k) := by
  nlinarith [mul_nonneg hr (sq_nonneg γ)]

/-- For a site tuple off the exception, the cost inequality bounds the
modulus by a fixed constant. -/
theorem modulus_le_of_cost {M q r k γ E : ℝ} (hm : 0 < M) (hq : 0 < q)
    (hg : 0 < γ) (hr : 0 ≤ r) (hM : M ≤ q ^ (1 - γ))
    (hgap : 0 < r - 1 - (1 + γ / 4) * (r * (1 - γ) + k))
    (hcost : (r - 1) * Real.log q ≤ (1 + γ / 4) * (r * Real.log M + k * Real.log q) + E) :
    q ≤ Real.exp (E / (r - 1 - (1 + γ / 4) * (r * (1 - γ) + k))) := by
  have h := Real.log_le_log hm hM
  rw [Real.log_rpow hq] at h
  rw [← Real.log_le_iff_le_exp hq, le_div_iff₀ hgap]
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr)
    (show 0 ≤ 1 + γ / 4 by linarith)
  linarith

/-- Lemma 3.1 conditional on the cost inequality and its fixed exception.
This gives one degree bound for every modulus, box and polynomial. -/
theorem support_of_cost (hn : 0 < n) {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 2)
    (hcost : RepetitionCost n D γ) :
    ∃ b : ℕ, ∀ q : ℕ, 2 ≤ q → ∀ H : Fin n → ℕ, (∀ i, 0 < H i) →
      (volume H : ℝ) ≤ (q : ℝ) ^ (1 - γ) →
      ∀ F : MvPolynomial (Fin n) ℤ, F.totalDegree ≤ D →
      HasEquation b (smoothSites q H F) := by
  let k : ℝ := (exponents n D).card
  obtain ⟨r, hr⟩ := exists_nat_gt (4 * (k + 1) / γ)
  have hrep := (div_lt_iff₀ hg).mp hr
  obtain ⟨P, hne, hP⟩ := hcost r hrep
  obtain ⟨E, hE⟩ := hP (P.totalDegree + 1) (Nat.succ_pos _)
  have hgap := cost_gap (Nat.cast_nonneg r) (show 0 ≤ k from Nat.cast_nonneg _) hg' hrep
  obtain ⟨Q, hQ⟩ := exists_nat_gt
    (Real.exp (E / ((r : ℝ) - 1 - (1 + γ / 4) * (r * (1 - γ) + k))))
  refine ⟨max Q P.totalDegree, ?_⟩
  intro q hq H hH hvol F hF
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast show 1 ≤ q by omega
  by_cases hsmall : q ≤ Q
  · let i : Fin n := ⟨0, hn⟩
    have hM : volume H ≤ q := by
      exact_mod_cast hvol.trans (Real.rpow_le_self_of_one_le hq₁ (by linarith))
    have hside : H i ≤ volume H :=
      Finset.single_le_prod (fun j _ => hH j) (Finset.mem_univ i)
    exact equation_of_short_side i
      (hside.trans (hM.trans (hsmall.trans (le_max_left ..)))) (fun _ hx => hx.1)
  · have hm : 0 < (volume H : ℝ) := by
      have hpos : 0 < volume H := Finset.prod_pos (fun j _ => hH j)
      exact_mod_cast hpos
    have hs : HasEquation P.totalDegree (smoothSites q H F) := by
      apply support_of_lifts (show 0 < q by omega) _ (fun i : ↥(exponents n D) => ((F.coeff i.val : ℤ) : ZMod q))
        P hne le_rfl
      intro a ha hac x hx
      by_contra h
      have ht := hE q hq H hH hvol F hF a ha hac x hx h
      have hbound := modulus_le_of_cost hm (show (0 : ℝ) < q by linarith)
        hg (Nat.cast_nonneg r) hvol hgap ht
      exact hsmall (Nat.cast_le.mp (hbound.trans hQ.le))
    obtain ⟨f, hf, hfd, hfz⟩ := hs
    exact ⟨f, hf, hfd.trans (le_max_right ..), hfz⟩

end ModularHyperbolas.Support
