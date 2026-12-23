module

public import ModularHyperbolas.Avoidance
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Minimal supports and sparse intersections

The input `SupportTheory` records the geometric facts about bounded-degree
irreducible varieties needed for the dimension argument in Lemma 4.1.
Given those facts, minimization over all subsequences and size exponents
implies nonconcentration uniformly in the coefficients of each test polynomial.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Support

open MvPolynomial Filter Finset

local notation "K" => AlgebraicClosure ℚ
local notation "Point" n:arg => (Fin n → K)

/-- Incidence and degree data for irreducible affine varieties over the
algebraic closure. A proper hypersurface cut can be covered by boundedly
many lower-dimensional components, each of bounded degree (Bézout). -/
structure SupportTheory (n : ℕ) where
  Variety : Type
  points : Variety → Set (Point n)
  dim : Variety → ℕ
  degree : Variety → ℕ
  affine : Variety
  whole : points affine = Set.univ
  dim_affine : dim affine = n
  zero_dim : ∀ V, dim V = 0 → (points V).Subsingleton
  cut : ∀ V (f : MvPolynomial (Fin n) K), (∃ v ∈ points V, eval v f ≠ 0) →
    ∃ T : Finset Variety, T.card ≤ degree V * f.totalDegree ∧
      (∀ W ∈ T, dim W < dim V ∧ degree W ≤ degree V * f.totalDegree) ∧
      ∀ x ∈ points V, eval x f = 0 → ∃ W ∈ T, x ∈ points W

variable {n : ℕ}

/-- Integer sites viewed in the geometric ambient space. -/
def geometricSites (S : Finset (Fin n → ℤ)) : Finset (Point n) :=
  S.map ⟨fun x i => (x i : K), fun _ _ h =>
    funext fun i => Int.cast_injective (congrFun h i)⟩

@[simp]
theorem card_geometricSites (S : Finset (Fin n → ℤ)) : (geometricSites S).card = S.card :=
  Finset.card_map _

/-- Pass an equation on integer points to the algebraic closure. -/
private theorem geometric_equation {S : Finset (Fin n → ℤ)} {b : ℕ}
    (heq : HasEquation b (↑S : Set (Fin n → ℤ))) :
    ∃ f : MvPolynomial (Fin n) K, (∃ v, eval v f ≠ 0) ∧ f.totalDegree ≤ b ∧
      ∀ x ∈ geometricSites S, eval x f = 0 := by
  obtain ⟨f, hf, hb, h⟩ := heq
  let a := algebraMap ℚ K
  refine ⟨MvPolynomial.map a f, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hf
    apply MvPolynomial.map_injective a a.injective
    apply MvPolynomial.funext
    intro x
    simp only [hz, map_zero]
  · simpa only [totalDegree, support_map_of_injective f a.injective] using hb
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    change eval (fun i => (z i : K)) (MvPolynomial.map a f) = 0
    simpa only [map_eval, Function.comp_def, map_intCast, map_zero] using
      congrArg a (h z hz)

variable (G : SupportTheory n)

/-- Retain the integer sites on the chosen support, inside the geometric space. -/
def retained (S : Finset (Fin n → ℤ)) (V : G.Variety) : Finset (Point n) := by
  classical
  exact (geometricSites S).filter fun x => x ∈ G.points V

@[simp]
theorem mem_retained {S : Finset (Fin n → ℤ)} {V : G.Variety} {x : Point n} :
    x ∈ retained G S V ↔ x ∈ geometricSites S ∧ x ∈ G.points V := by
  classical
  simp [retained]

/-- A fixed dimension in `[1,n-1]`, uniformly bounded degree and
power-sized sets of sites on which all proper polynomial cuts of each
fixed degree eventually have subpower size. -/
def MinimalFamily (M : ℕ → ℕ) (S : ℕ → Finset (Fin n → ℤ)) : Prop :=
  ∃ d D : ℕ, 1 ≤ d ∧ d < n ∧ ∃ α : ℝ, 0 < α ∧ ∃ V : ℕ → G.Variety,
    (∀ i, G.dim (V i) = d ∧ G.degree (V i) ≤ D ∧
      (M i : ℝ) ^ α ≤ (retained G (S i) (V i)).card) ∧
    ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      SparseZeros (retained G (S i) (V i)) (G.points (V i)) b ⌊(M i : ℝ) ^ ε⌋₊

private theorem select_subseq {p : ℕ → Prop} (hf : ∃ᶠ i in atTop, p i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, p (φ i) := by
  choose f hlt hp using frequently_atTop'.mp hf
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ j => f j)
  refine ⟨φ, strictMono_nat_of_lt_succ fun i => hlt (φ i), ?_⟩
  rintro (_ | i)
  · exact hp 0
  · exact hp (φ i)

variable {M : ℕ → ℕ} {S : ℕ → Finset (Fin n → ℤ)}

/-- The natural number being minimized is an upper bound on the dimension.
The degree bound and positive exponent are both allowed to vary. -/
private def eligible (M : ℕ → ℕ) (S : ℕ → Finset (Fin n → ℤ)) (d : ℕ) : Prop :=
  ∃ D : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ᶠ i in atTop, ∃ V : G.Variety,
    G.dim V ≤ d ∧ G.degree V ≤ D ∧ (M i : ℝ) ^ α ≤ (retained G (S i) V).card

private theorem no_lower_dim {d : ℕ} (hmin : ∀ j < d, ¬ eligible G M S j)
    (D : ℕ) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in atTop, ∀ V : G.Variety, G.dim V < d → G.degree V ≤ D →
      ((retained G (S i) V).card : ℝ) < (M i : ℝ) ^ α := by
  by_cases h : 0 < d
  · have hsmall : ¬ ∃ᶠ i in atTop, ∃ V : G.Variety,
        G.dim V ≤ d - 1 ∧ G.degree V ≤ D ∧
        (M i : ℝ) ^ α ≤ (retained G (S i) V).card :=
      fun hf => hmin (d - 1) (by omega) ⟨D, α, ha, hf⟩
    filter_upwards [not_frequently.mp hsmall] with i hi V hv hd
    exact lt_of_not_ge fun hn => hi ⟨V, by omega, hd, hn⟩
  · exact Eventually.of_forall fun _ V hv => by omega

private theorem power_tendsto (hM : Tendsto M atTop atTop) {α : ℝ} (ha : 0 < α) :
    Tendsto (fun i => (M i : ℝ) ^ α) atTop atTop :=
  (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hM)

/-- Uniform sparsity follows from the dimension drop for every proper
hypersurface cut, including cuts whose coefficients vary with the index. -/
private theorem sparse_of_min {d : ℕ} (hmin : ∀ j < d, ¬ eligible G M S j)
    (hM : Tendsto M atTop atTop) (D b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ V : G.Variety, G.dim V ≤ d → G.degree V ≤ D →
      SparseZeros (retained G (S i) V) (G.points V) b ⌊(M i : ℝ) ^ ε⌋₊ := by
  classical
  have he' : 0 < ε / 2 := by positivity
  filter_upwards [no_lower_dim G hmin (D * b) he',
    (power_tendsto hM he').eventually (eventually_ge_atTop (↑(D * b) : ℝ)),
    hM.eventually (eventually_gt_atTop 0)] with i hi hlarge hi0 V hdim hD f hf hv T hT hz
  obtain ⟨C, hC, hlow, hcover⟩ := G.cut V f hv
  have hc : C.card ≤ D * b := hC.trans (Nat.mul_le_mul hD hf)
  have hsub : T ⊆ C.biUnion (retained G (S i)) := by
    intro x hx
    obtain ⟨hx', hv'⟩ := (mem_retained G).mp (hT hx)
    obtain ⟨W, hw, hW⟩ := hcover x hv' (hz x hx)
    exact mem_biUnion.mpr ⟨W, hw, (mem_retained G).mpr ⟨hx', hW⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  apply Nat.le_floor
  calc
    _ ≤ (↑(∑ W ∈ C, (retained G (S i) W).card) : ℝ) := Nat.cast_le.mpr hcard
    _ = ∑ W ∈ C, ((retained G (S i) W).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _W ∈ C, (M i : ℝ) ^ (ε / 2) := by
      refine sum_le_sum fun W hw => ?_
      obtain ⟨h1, h2⟩ := hlow W hw
      exact (hi W (h1.trans_le hdim) (h2.trans (Nat.mul_le_mul hD hf))).le
    _ = (C.card : ℝ) * (M i : ℝ) ^ (ε / 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M i : ℝ) ^ (ε / 2) * (M i : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hlarge) (by positivity)
    _ = (M i : ℝ) ^ ε := by
      rw [← Real.rpow_add (by exact_mod_cast hi0 : (0 : ℝ) < M i), add_halves]

@[simp]
theorem retained_affine (S : Finset (Fin n → ℤ)) :
    retained G S G.affine = geometricSites S := by
  ext x
  simp [G.whole]

/-- Lemma 4.1, the minimal dimension and nonconcentration argument.
The conclusion holds after a strict subsequence. The geometric incidence
facts are supplied by `G`. -/
theorem minimal_family (M : ℕ → ℕ) (S : ℕ → Finset (Fin n → ℤ))
    (hM : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (hsize : ∀ i, (M i : ℝ) ^ δ ≤ (S i).card) {b : ℕ}
    (heq : ∀ i, HasEquation b (↑(S i) : Set (Fin n → ℤ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MinimalFamily G (M ∘ φ) (S ∘ φ) := by
  classical
  have hstart : eligible G M S n := by
    refine ⟨G.degree G.affine, δ, hδ, (Eventually.of_forall fun i => ?_).frequently⟩
    exact ⟨G.affine, G.dim_affine.le, le_rfl, by simpa using hsize i⟩
  have hex : ∃ d, eligible G M S d := ⟨n, hstart⟩
  let d := Nat.find hex
  have hmin : ∀ j < d, ¬ eligible G M S j := fun _ hj => Nat.find_min hex hj
  -- Minimality also excludes ambient dimension, because the entire set
  -- of sites lies on a proper hypersurface for each index.
  have hlt : d < n := by
    by_contra! hn
    have hhalf : 0 < δ / 2 := by positivity
    obtain ⟨i, hi, hl⟩ :=
      ((sparse_of_min G hmin hM (G.degree G.affine) b hhalf).and
        ((power_tendsto hM hhalf).eventually (eventually_gt_atTop 1))).exists
    obtain ⟨f, ⟨v, hv⟩, hb, hz⟩ := geometric_equation (heq i)
    have hc := hi G.affine (G.dim_affine.le.trans hn) le_rfl f hb
      ⟨v, by rw [G.whole]; trivial, hv⟩
      (geometricSites (S i)) (by simp) hz
    rw [card_geometricSites] at hc
    have hi' : (M i : ℝ) ^ δ ≤ (M i : ℝ) ^ (δ / 2) :=
      (hsize i).trans ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
    have hpos : 0 < (M i : ℝ) := by
      by_contra! h
      have he := le_antisymm h (Nat.cast_nonneg _)
      rw [he, Real.zero_rpow hhalf.ne'] at hl
      exact not_lt_of_ge zero_le_one hl
    have hh : (M i : ℝ) ^ (δ / 2) < (M i : ℝ) ^ δ := by
      calc
        _ < (M i : ℝ) ^ (δ / 2) * (M i : ℝ) ^ (δ / 2) :=
          lt_mul_of_one_lt_right (by positivity) hl
        _ = _ := by rw [← Real.rpow_add hpos, add_halves]
    exact hh.not_ge hi'
  obtain ⟨D, α, ha, hf⟩ := (Nat.find_spec hex : eligible G M S d)
  have hdim : 1 ≤ d := by
    obtain ⟨i, ⟨V, hV, _, hv⟩, hi⟩ :=
      (hf.and_eventually ((power_tendsto hM ha).eventually (eventually_gt_atTop 1))).exists
    by_contra! hd
    have h1 : (retained G (S i) V).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      exact fun h₁ h₂ => G.zero_dim V (by omega)
        ((mem_retained G).mp h₁).2 ((mem_retained G).mp h₂).2
    exact (lt_of_lt_of_le hi hv).not_ge (by exact_mod_cast h1)
  -- Discard the finitely many indices where a smaller dimension could
  -- support this degree bound and exponent.
  obtain ⟨φ, hφ, hφ'⟩ := select_subseq (hf.and_eventually (no_lower_dim G hmin D ha))
  choose V hV hD hs using fun i => (hφ' i).1
  refine ⟨φ, hφ, d, D, hdim, hlt, α, ha, V, ?_, ?_⟩
  · intro i
    refine ⟨le_antisymm (hV i) ?_, hD i, hs i⟩
    exact le_of_not_gt fun h => ((hφ' i).2 (V i) h (hD i)).not_ge (hs i)
  · intro c ε he
    filter_upwards [hφ.tendsto_atTop.eventually (sparse_of_min G hmin hM D c he)] with i hi
    exact hi (V i) (hV i) (hD i)

/-- For separation from a set of integer sites the coefficients of the
test polynomial can be descended to ℚ without raising its degree. Expand the
coefficients in a common ℚ-basis of the algebraic closure. If a polynomial
does not vanish at a given geometric point, some coordinate polynomial
distinguishes that point as well. -/
theorem rational_separator {z : Point n} {F : MvPolynomial (Fin n) K}
    (h : eval z F ≠ 0) :
    ∃ f : MvPolynomial (Fin n) ℚ, f.totalDegree ≤ F.totalDegree ∧
      (∀ x : Fin n → ℤ, eval (fun j => (x j : K)) F = 0 →
        eval (fun j => (x j : ℚ)) f = 0) ∧
      eval z (MvPolynomial.map (algebraMap ℚ K) f) ≠ 0 := by
  classical
  let e := Module.Free.chooseBasis ℚ K
  let I := F.support.biUnion fun d => (e.repr (F.coeff d)).support
  let f := fun i => ∑ d ∈ F.support, monomial d (e.coord i (F.coeff d))
  have hcoeff (d) (hd : d ∈ F.support) :
      ∑ i ∈ I, e.coord i (F.coeff d) • e i = F.coeff d := by
    have hrepr := e.linearCombination_repr (F.coeff d)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    simp only [Module.Basis.coord_apply]
    refine Eq.trans (sum_subset ?_ ?_).symm hrepr
    · exact fun i hi => mem_biUnion.mpr ⟨d, hd, hi⟩
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have heval (i) (x : Fin n → ℤ) :
      eval (fun j => (x j : ℚ)) (f i) = e.coord i (eval (fun j => (x j : K)) F) := by
    rw [eval_eq _ F, map_sum]
    simp only [map_sum, eval_monomial, Finsupp.prod]
    apply sum_congr rfl
    intro d _
    let a : ℚ := ∏ j ∈ d.support, (x j : ℚ) ^ d j
    have he : F.coeff d * (∏ j ∈ d.support, (x j : K) ^ d j) = a • F.coeff d := by
      simp only [a, Rat.smul_def, Rat.cast_prod, Rat.cast_pow, Rat.cast_intCast]
      rw [mul_comm]
    rw [he, map_smul, smul_eq_mul, mul_comm]
  have hcomb : ∑ i ∈ I, eval z (MvPolynomial.map (algebraMap ℚ K) (f i)) * e i = eval z F := by
    rw [eval_eq _ F]
    simp only [f, map_sum, map_monomial, eval_monomial, Finsupp.prod, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    conv_rhs => rw [← hcoeff d hd, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_right_comm, Algebra.smul_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcomb ▸ h :
    ∑ i ∈ I, eval z (MvPolynomial.map (algebraMap ℚ K) (f i)) * e i ≠ 0)
  refine ⟨f i, totalDegree_finsetSum_le fun d hd => ?_, ?_, left_ne_zero_of_mul hi⟩
  · exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  · intro x hx
    rw [heval, hx, map_zero]

/-- Additional geometric separation input for the last part of Lemma 4.1.
For space curves this is the bounded-degree projection assertion. -/
def SupportTheory.Separates : Prop :=
  ∀ (V : G.Variety) (z : Point n), z ∉ G.points V →
    ∃ F : MvPolynomial (Fin n) K, F.totalDegree ≤ G.degree V ∧
      (∀ x ∈ G.points V, eval x F = 0) ∧ eval z F ≠ 0

/-- The common geometric zero set of the rational equations of degree at
most `D` vanishing on `T`. -/
def rationalLocus (D : ℕ) (T : Finset (Point n)) : Set (Point n) :=
  {z | ∀ f : MvPolynomial (Fin n) ℚ, f.totalDegree ≤ D →
    (∀ x ∈ T, eval x (MvPolynomial.map (algebraMap ℚ K) f) = 0) →
    eval z (MvPolynomial.map (algebraMap ℚ K) f) = 0}

/-- The finite descent step. Every sufficiently large subset of the retained
sites determines the same support by rational equations of bounded degree. -/
theorem rationalLocus_eq (hsep : G.Separates) {V : G.Variety} {D B : ℕ}
    {S : Finset (Fin n → ℤ)} {T : Finset (Point n)} (hD : G.degree V ≤ D)
    (hnc : SparseZeros (retained G S V) (G.points V) D B)
    (ht : T ⊆ retained G S V) (hsize : B < T.card) :
    rationalLocus D T = G.points V := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hz'
    obtain ⟨F, hd, hzero, hn⟩ := hsep V z hz'
    obtain ⟨f, hf, hrat, hne⟩ := rational_separator hn
    apply hne
    apply hz f (hf.trans (hd.trans hD))
    intro x hx
    obtain ⟨hs, hv⟩ := (mem_retained G).mp (ht hx)
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hs
    have h := hrat y (hzero _ hv)
    change eval (fun j => (y j : K)) (MvPolynomial.map (algebraMap ℚ K) f) = 0
    simpa only [map_eval, Function.comp_def, map_intCast, map_zero] using
      congrArg (algebraMap ℚ K) h
  · intro z hz f hd hf
    by_contra h
    apply hsize.not_ge
    apply hnc _ _ ⟨z, hz, h⟩ T ht hf
    simpa only [totalDegree, support_map_of_injective f (algebraMap ℚ K).injective] using hd

/-- Set-theoretic descent at every sufficiently large index, conditional on
geometric separation. The statement concerns equations over ℚ. Giving the
closed set a reduced scheme structure is a further geometric construction. -/
theorem MinimalFamily.rational_equations (hsep : G.Separates)
    (hM : Tendsto M atTop atTop) (h : MinimalFamily G M S) :
    ∃ D : ℕ, ∃ V : ℕ → G.Variety, ∃ α : ℝ, 0 < α ∧
      (∀ i, (M i : ℝ) ^ α ≤ (retained G (S i) (V i)).card) ∧
      ∀ᶠ i in atTop, rationalLocus D (retained G (S i) (V i)) = G.points (V i) := by
  obtain ⟨_, D, _, _, α, ha, V, hv, hnc⟩ := h
  have hh : 0 < α / 2 := by positivity
  refine ⟨D, V, α, ha, fun i => (hv i).2.2, ?_⟩
  filter_upwards [hnc D _ hh, (power_tendsto hM hh).eventually (eventually_gt_atTop 1),
    hM.eventually (eventually_gt_atTop 0)] with i hi hpow hi0
  apply rationalLocus_eq G hsep (hv i).2.1 hi (Finset.Subset.refl _)
  apply Nat.cast_lt (α := ℝ) |>.mp
  calc
    _ ≤ (M i : ℝ) ^ (α / 2) := Nat.floor_le (by positivity)
    _ < (M i : ℝ) ^ (α / 2) * (M i : ℝ) ^ (α / 2) :=
      lt_mul_of_one_lt_right (by positivity) hpow
    _ = (M i : ℝ) ^ α := by
      rw [← Real.rpow_add (by exact_mod_cast hi0 : (0 : ℝ) < M i), add_halves]
    _ ≤ _ := (hv i).2.2

end ModularHyperbolas.Support
