module

public import ModularHyperbolas
public import BoxMoments.Relative.Counting
public import BoxMoments.Vojta.Finite
public import BoxMoments.Surface.Primes

/-!
# The translated-box theorems via the clustered interpolation proof

This optional file connects two separately buildable libraries. Use
`python3 scripts/verify_companion.py` with both folders present.

We keep the old local polynomial and counting definitions literally.
The geometric side is supplied by the relative models in the companion
paper. The proof of the strict bound uses no `ModelAlternative`, smooth
incidence hypothesis or differential expansion from the earlier argument.
The fixed-pair inequality and resolution and curve inputs are explicit.
-/

@[expose] public section

noncomputable section

namespace ModularHyperbolas.Companion

open Finset MvPolynomial

variable {n q p : ℕ} {d : Fin n → ℕ} {F : ℕ → MvPolynomial (Fin n) ℤ}
    {x : Fin n → ℤ}

def coefficients (q : ℕ) (f : MvPolynomial (Fin n) ℤ) : BoxMoments.Coeff (Fin n) (ZMod q) :=
  fun e => ((f.coeff (Finsupp.equivFunOnFinite.symm e) : ℤ) : ZMod q)

def system (q : ℕ) (F : ℕ → MvPolynomial (Fin n) ℤ) : BoxMoments.Path.Systems (Fin n) q :=
  fun p => [coefficients q (F p)]

/-- A coefficient can be lifted before using the rectangular support.
The support condition is needed only over the full local residue ring. -/
theorem value {m : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin n) ℤ)
    (h : ∀ i, (MvPolynomial.map (Int.castRingHom (ZMod m)) f).degreeOf i ≤ d i)
    (a : ZMod q →+* R) (b : ZMod m →+* R) (z : Fin n → R) :
    BoxMoments.Grid.value (BoxMoments.Grid.rect d) (coefficients q f) a z = eval₂Hom (Int.castRingHom R) z f := by
  have he := congrArg (eval₂Hom b z) (BoxMoments.Grid.poly_coeff d _ h)
  rw [BoxMoments.Grid.eval_poly,eval₂Hom_map_hom,
    show b.comp (Int.castRingHom (ZMod m)) = Int.castRingHom R by exact Subsingleton.elim _ _] at he
  simpa [BoxMoments.Grid.value,coefficients,coeff_map] using he

theorem exact_power (hq : 2 ≤ q) (hp : p.Prime) (hd : p ∣ q) :
    0 < q.factorization p ∧ ¬p^(q.factorization p + 1) ∣ q := by
  have hh : q ≠ 0 := by omega
  refine ⟨(hp.pow_dvd_iff_le_factorization hh).mp (by simpa),?_⟩
  rw [hp.pow_dvd_iff_le_factorization hh]
  exact Nat.not_succ_le_self _

theorem good (hq : 2 ≤ q) (h : LocalConditions q d F x) (K : ℕ) :
    BoxMoments.Path.Good (BoxMoments.Grid.rect d) (system q F) K x := by
  constructor
  · intro p hp hd c hc
    obtain ⟨he,hm⟩ := exact_power hq hp hd
    obtain ⟨hb,hz,_⟩ := h p _ hp he (Nat.ordProj_dvd q p) hm
    obtain rfl := List.mem_singleton.mp hc
    rw [value _ hb _ (RingHom.id _)]
    exact (eval_map _ _ _).symm.trans hz
  intro p inst hd u _ hu hh
  have hp : p.Prime := inst.out
  obtain ⟨he,hm⟩ := exact_power hq hp hd
  obtain ⟨hb,_,_,hn⟩ := h p _ hp he (Nat.ordProj_dvd q p) hm
  let b := Polynomial.C.comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  have ht := hh (coefficients q (F p)) (List.mem_singleton_self _)
  rw [value _ hb _ (b.comp (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)))] at ht
  have hi (i) : (u i).eval 0 = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (x i) := by
    rw [hu,map_intCast]
  have hz : eval₂Hom b u (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p)) = 0 := by
    rw [eval₂Hom_map_hom,show b.comp _ = Int.castRingHom _ by exact Subsingleton.elim _ _]
    exact ht
  intro i
  obtain ⟨c,hc⟩ := hn u hi hz i
  rw [hc,Polynomial.natDegree_C]

variable {pairs : BoxMoments.Geometry.FixedPair → Prop}

/-- The relative construction for a single rectangular support at all small exponents. -/
def Inputs (pairs : BoxMoments.Geometry.FixedPair → Prop) (d : Fin n → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    BoxMoments.Relative.Required pairs (BoxMoments.Grid.rect d) ε

theorem same_volume (H : Fin n → ℕ) : BoxMoments.volume H = (volume H : ℝ) := by
  simp [volume,BoxMoments.volume,BoxMoments.vol,BoxMoments.sides]

theorem same_weight (d H : Fin n → ℕ) :
    BoxMoments.budget d (BoxMoments.sides H) univ = (weightedVolume d H : ℝ) := by
  simp [weightedVolume,BoxMoments.budget,BoxMoments.sides]

/-- The argument through the clustered and exact comparisons gives precisely
the strict bound used by the original partition theorem. -/
theorem strict [NeZero n] (hd : ∀ i, 0 < d i) (hv : ∀ X, pairs X → X.inequality)
    (h : Inputs pairs d) : StrictBound d := by
  intro γ δ hg _ hδ
  let ε := min δ 1
  have he : 0 < ε := lt_min hδ one_pos
  have he' : ε ≤ 1 := min_le_right _ _
  obtain ⟨A,_,hA,_⟩ := BoxMoments.Relative.endpoint hv (h ε he he')
    (BoxMoments.Path.rect_window hd) he he'
  refine ⟨A + 1,add_pos_of_nonneg_of_pos hA.nonneg one_pos,?_⟩
  intro q hq a H hH F S hS hc hM
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hf := BoxMoments.fits_rect (BoxMoments.sides_ge_one hH)
    ((same_weight d H).le.trans (hM.trans (Real.rpow_le_self_of_one_le hq' (by linarith))))
  have hs : S ⊆ BoxMoments.sites a H :=
    fun x hx => BoxMoments.mem_sites.mpr fun i => BoxMoments.mem_interval.mpr (hS hx i)
  have ht := hA.bound q hq (system q F) a H hH hf S hs (fun x hx => good hq (hc x hx) _)
  rw [same_volume] at ht
  have hm : 1 ≤ (volume H:ℝ) := (BoxMoments.volume_ge_one hH).trans_eq (same_volume H)
  exact ht.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_le_rpow_of_exponent_le hm (min_le_left δ 1))
    (Real.rpow_nonneg (by positivity) _) (add_nonneg hA.nonneg zero_le_one))

theorem weighted [NeZero n] (hd : ∀ i, 0 < d i) (hv : ∀ X, pairs X → X.inequality)
    (h : Inputs pairs d) : WeightedBound d :=
  weighted_of_strict hd (strict hd hv h)

theorem products [NeZero n] (hv : ∀ X, pairs X → X.inequality)
    (h : Inputs pairs (fun _ : Fin n => 1)) : UnitBound n :=
  unit_of_weighted (NeZero.pos n) (weighted (fun _ => Nat.one_pos) hv h)

/-- Theorem 1.3 with a different polynomial over each prime-power ring. -/
theorem local_polynomials [NeZero n] (hd : ∀ i, 0 < d i)
    (hv : ∀ X, pairs X → X.inequality) (h : Inputs pairs d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ),
      (∀ i, 0 < H i) →
      ∀ (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p)))
        (S : Finset (Fin n → ℤ)), (↑S : Set _) ⊆ box a H →
        (∀ x ∈ S, ResidueConditions q d G x) →
        (S.card : ℝ) ≤ C * (volume H : ℝ) ^ ε * (1 + (weightedVolume d H : ℝ) / q) := by
  obtain ⟨C,hC,hb⟩ := weighted hd hv h ε hε
  refine ⟨C,hC,?_⟩
  intro q hq a H hH G S hs hl
  obtain ⟨F,hF⟩ := lift_local hq G
  exact hb q hq a H hH F S hs (fun x hx => (hF d x).mpr (hl x hx))

/-- Theorem 1.1 with the offset count expanded and one constant for both dimensions. -/
theorem offsets (hv : ∀ X, pairs X → X.inequality)
    (h₂ : Inputs pairs (fun _ : Fin 2 => 1)) (h₃ : Inputs pairs (fun _ : Fin 3 => 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n = 2 ∨ n = 3 →
      ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
        ∀ c : (ZMod q)ˣ,
          (((Fintype.piFinset fun i => Finset.Ioc (0 : ℤ) (H i : ℤ)).filter
            (fun x => (∏ i, ((a i + x i : ℤ) : ZMod q)) = (c : ZMod q))).card : ℝ) ≤
          C * ((∏ i, H i : ℕ) : ℝ) ^ ε * (1 + ((∏ i, H i : ℕ) : ℝ) / q) := by
  obtain ⟨A,hA,hA'⟩ := products hv h₂ ε hε
  obtain ⟨B,_,hB'⟩ := products hv h₃ ε hε
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro m hm q hq a H hH c
  have hb : (↑(fibre a H c).card : ℝ) ≤
      max A B * (volume H : ℝ) ^ ε * (1 + (volume H : ℝ) / q) := by
    rcases hm with rfl|rfl
    · exact (hA' q hq a H hH c).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    exact (hB' q hq a H hH c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  rw [← offset_count] at hb
  simpa only [sites,Pi.zero_apply,zero_add,volume] using hb

section Threefold

open BoxMoments.Surface.Boundary

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Tower E V}

/-- Intersecting against the hyperplane direction removes both sets
of exceptional classes. It is nonnegative on the full closed cone. -/
def degree (B : Tower E V) : V →ₗ[ℝ] ℝ :=
  B.points.push.comp B.lines.push

theorem read_degree (B : Tower E V) (v : Coordinates) :
    degree B (B.strict v) = v infinity := by
  change B.points.push (B.lines.push (B.lines.expand (B.first v,difference 1 v))) = _
  rw [B.lines.push_expand]
  exact B.points.push_expand (v infinity,difference 2 v)

def effective (G : Classes B) : PointedCone ℝ V :=
  (PointedCone.positive ℝ Coordinates).comap G.equivalence.symm.toLinearMap

theorem all_primes (G : Classes B) (x : V) : x ∈ effective G ↔
    x ∈ closure (PointedCone.hull ℝ (Set.range B.prime ∪ Set.range G.horizontal) : Set V) := by
  obtain ⟨v,rfl⟩ := G.surjective x
  change 0 ≤ G.equivalence.symm (B.strict v) ↔ B.strict v ∈ BoxMoments.Sections.cone G.primes
  rw [G.coordinates,G.orthant]

theorem log_class (B : Tower E V) :
    B.K + B.D = (-3:ℝ) • B.hyperplane + (2:ℝ) • B.pointSum + B.lineSum := by
  simpa using B.global_formula 0

theorem pole_class (B : Tower E V) :
    B.H = (4:ℝ) • B.hyperplane - (2:ℝ) • B.pointSum - B.lineSum := by
  have h : B.K + B.D + B.H = B.hyperplane := by
    have h1 := B.global_formula 1
    norm_num at h1
    exact h1
  rw [log_class] at h
  rw [eq_sub_of_add_eq' h]
  module

/-- Realization of the numerical data in the first library. -/
def threefold (G : Classes B) : Threefold.DivisorData V where
  cone := (effective G).toConvexCone
  B := B.hyperplane
  P := B.pointSum
  Q := B.lineSum
  L := B.K + B.D
  H := B.H
  test := degree B
  nonneg x hx := by
    obtain ⟨v,rfl⟩ := G.surjective x
    change 0 ≤ G.equivalence.symm (B.strict v) at hx
    rw [G.coordinates] at hx
    rw [read_degree]
    exact hx infinity
  testB := by
    simp only [degree,LinearMap.comp_apply,Tower.hyperplane,B.points.composite,B.lines.composite]
  testP := by
    simp [degree,Tower.pointSum,B.points.contracted,B.lines.composite]
  testQ := by
    simp [degree,Tower.lineSum,B.lines.contracted]
  memP := by
    change B.pointSum ∈ effective G
    apply Submodule.sum_mem
    intro P _
    rw [← B.point_prime]
    exact G.prime_nonneg (Or.inl ⟨P.val,rfl⟩)
  memQ := by
    change B.lineSum ∈ effective G
    apply Submodule.sum_mem
    intro L _
    rw [← B.line_prime]
    exact G.prime_nonneg (Or.inl ⟨L.val,rfl⟩)
  logClass := log_class B
  poleClass := pole_class B

/-- Proposition 13.1 with the cone generated by the boundary and affine
primes. This uses the ordinary blowup formulas and the class data.
Neither the threshold nor an intersection functional is an input. -/
theorem gap (G : Classes B) (k : Type) [Field k] :
    sInf {t : ℝ | 0 ≤ t ∧ B.K + B.D + t • B.H ∈
      closure (PointedCone.hull ℝ (Set.range B.prime ∪ Set.range G.horizontal) : Set V)} -
      sSup (Threefold.ratios k) = 1/4 := by
  have he : {t : ℝ | 0 ≤ t ∧ B.K + B.D + t • B.H ∈
      closure (PointedCone.hull ℝ (Set.range B.prime ∪ Set.range G.horizontal) : Set V)} =
      (threefold G).admissible := by
    ext t
    exact and_congr_right fun _ => (all_primes G _).symm
  rw [he]
  exact (threefold G).interpolation_gap k

end Threefold

/-- Theorem 1.3 from the upstream inequality for bounded degree. -/
theorem local_polynomials_of_bounded_degree [NeZero n] (hd : ∀ i, 0 < d i)
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (h : Inputs BoxMoments.Vojta.compatible d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ),
      (∀ i, 0 < H i) →
      ∀ (G : ∀ p : ℕ, MvPolynomial (Fin n) (ZMod (p ^ q.factorization p)))
        (S : Finset (Fin n → ℤ)), (↑S : Set _) ⊆ box a H →
        (∀ x ∈ S, ResidueConditions q d G x) →
        (S.card : ℝ) ≤ C * (volume H : ℝ) ^ ε * (1 + (weightedVolume d H : ℝ) / q) :=
  local_polynomials hd (BoxMoments.Vojta.fixed_pairs v) h ε hε

/-- Theorem 1.1 with the upstream proposition and compatible models exposed. -/
theorem offsets_of_bounded_degree (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (h₂ : Inputs BoxMoments.Vojta.compatible (fun _ : Fin 2 => 1))
    (h₃ : Inputs BoxMoments.Vojta.compatible (fun _ : Fin 3 => 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n = 2 ∨ n = 3 →
      ∀ q : ℕ, 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
        ∀ c : (ZMod q)ˣ,
          (((Fintype.piFinset fun i => Finset.Ioc (0 : ℤ) (H i : ℤ)).filter
            (fun x => (∏ i, ((a i + x i : ℤ) : ZMod q)) = (c : ZMod q))).card : ℝ) ≤
          C * ((∏ i, H i : ℕ) : ℝ) ^ ε * (1 + ((∏ i, H i : ℕ) : ℝ) / q) :=
  offsets (BoxMoments.Vojta.fixed_pairs v) h₂ h₃ ε hε

end ModularHyperbolas.Companion

#print axioms ModularHyperbolas.Companion.value
#print axioms ModularHyperbolas.Companion.exact_power
#print axioms ModularHyperbolas.Companion.good
#print axioms ModularHyperbolas.Companion.same_volume
#print axioms ModularHyperbolas.Companion.same_weight
#print axioms ModularHyperbolas.Companion.strict
#print axioms ModularHyperbolas.Companion.weighted
#print axioms ModularHyperbolas.Companion.products
#print axioms ModularHyperbolas.Companion.local_polynomials
#print axioms ModularHyperbolas.Companion.offsets
#print axioms ModularHyperbolas.Companion.read_degree
#print axioms ModularHyperbolas.Companion.all_primes
#print axioms ModularHyperbolas.Companion.log_class
#print axioms ModularHyperbolas.Companion.pole_class
#print axioms ModularHyperbolas.Companion.threefold
#print axioms ModularHyperbolas.Companion.gap
#print axioms ModularHyperbolas.Companion.local_polynomials_of_bounded_degree
#print axioms ModularHyperbolas.Companion.offsets_of_bounded_degree
