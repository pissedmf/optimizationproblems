module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Incidence cuts for interpolation (Section 6)

Work on the closed points of the parameter variety in the Zariski topology.
A point of the reference curve imposes a closed incidence condition. Outside
a finite set of parameters representing the reference image, each parameter
satisfies only finitely many of these conditions.

The dimension argument below uses mathlib's Krull dimension. At each step we
select a point cutting **every** infinite component of the current locus.
This gives a finite common locus, which suffices for the marked evaluation
argument. Constructing the parameter variety with the required dimension
and applying the algebraic fibre dimension theorem are separate inputs.
-/

@[expose] public section

namespace ModularHyperbolas.Interpolation

open TopologicalSpace Order Set

variable {T I : Type*} [TopologicalSpace T] [NoetherianSpace T] [T1Space T]
    [Infinite I]

/-- Parameters whose curves contain all the chosen points. -/
def locus (H : I → Set T) (s : Finset I) : Set T := ⋂ i ∈ s, H i

/-- Bound the dimensions of all infinite irreducible closed subsets of `C`. -/
def HeightBound (C : Set T) (d : ℕ) : Prop :=
  ∀ Z : IrreducibleCloseds T, (Z : Set T) ⊆ C → (Z : Set T).Infinite → height Z ≤ d

omit [T1Space T] [NoetherianSpace T] in
theorem heightBound_univ {d : ℕ} (hd : topologicalKrullDim T ≤ d) :
    HeightBound (univ : Set T) d := by
  intro Z _ _
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_natCast]
  exact (height_le_krullDim Z).trans hd

/-- A closed zero-dimensional locus has finitely many closed points. -/
theorem finite_of_heightBound_zero {C : Set T} (hc : IsClosed C) (h : HeightBound C 0) :
    C.Finite := by
  obtain ⟨D, hf, hcl, hir, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  refine hf.sUnion fun Z hz => ?_
  by_contra hz'
  let R : IrreducibleCloseds T := ⟨Z, hir Z hz, hcl Z hz⟩
  have h0 : height R = 0 := le_bot_iff.mp (h R (subset_sUnion_of_mem hz) hz')
  obtain ⟨x, hx⟩ := (hir Z hz).nonempty
  let P : IrreducibleCloseds T := ⟨{x}, isIrreducible_singleton, isClosed_singleton⟩
  have hp : P ≤ R := singleton_subset_iff.mpr hx
  have hsub : Z ⊆ {x} := (height_eq_zero.mp h0) hp
  exact hz' ((finite_singleton x).subset hsub)

omit [T1Space T] in
/-- One new incidence condition decreases the height bound by one. -/
theorem cut {H : I → Set T} {F C : Set T} (hf : F.Finite)
    (hfin : ∀ w ∉ F, {i | w ∈ H i}.Finite)
    (hc : IsClosed C) {d : ℕ} (h : HeightBound C (d + 1)) (s : Finset I) :
    ∃ i ∉ s, HeightBound (C ∩ H i) d := by
  classical
  obtain ⟨D, hD, hcl, hir, hC⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let bad (V : Set T) := {i | V ⊆ H i}
  have hbad : (⋃ V ∈ {V ∈ D | V.Infinite}, bad V).Finite := by
    apply (hD.sep fun V => V.Infinite).biUnion
    rintro V ⟨_, hinf⟩
    obtain ⟨w, hw, hwF⟩ := Set.not_subset.mp (show ¬ V ⊆ F from fun hv => hinf (hf.subset hv))
    exact (hfin w hwF).subset fun _ hsub => hsub hw
  obtain ⟨i, hi⟩ := (s.finite_toSet.union hbad).exists_notMem
  refine ⟨i, fun h' => hi (Or.inl h'), ?_⟩
  intro Z hZ hInf
  have hsub : (Z : Set T) ⊆ ⋃₀ D := hC ▸ (hZ.trans inter_subset_left)
  obtain ⟨V, hv, hzv⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible
    hD.toFinset (by simpa using hcl) (by simpa using hsub)
  have hv' := hD.mem_toFinset.mp hv
  let R : IrreducibleCloseds T := ⟨V, hir V hv', hcl V hv'⟩
  have hinf : V.Infinite := hInf.mono hzv
  have hlt : Z < R := by
    refine lt_of_le_not_ge hzv fun hR => hi (Or.inr ?_)
    exact mem_biUnion ⟨hv', hinf⟩ (show V ⊆ H i from
      (show V ⊆ (Z : Set T) from hR).trans (hZ.trans inter_subset_right))
  have hR := h R (by rw [hC]; exact subset_sUnion_of_mem hv') hinf
  exact ENat.lt_natCast_add_one_iff.mp (by simpa using height_le_coe_iff.mp hR Z hlt)

/-- Select exactly `d` distinct points with a finite common incidence locus.
The exceptional parameters `F` are allowed to satisfy every condition. -/
theorem incidence_cuts {H : I → Set T} {F : Set T} (hf : F.Finite)
    (hfin : ∀ w ∉ F, {i | w ∈ H i}.Finite) (hcl : ∀ i, IsClosed (H i))
    {d : ℕ} (hd : topologicalKrullDim T ≤ d) :
    ∃ s : Finset I, s.card = d ∧ (locus H s).Finite := by
  classical
  have aux (m : ℕ) (s : Finset I) (hb : HeightBound (locus H s) m) :
      ∃ t : Finset I, t.card = s.card + m ∧ (locus H t).Finite := by
    have hc : IsClosed (locus H s) := isClosed_biInter fun i _ => hcl i
    induction m generalizing s with
    | zero => exact ⟨s, by simp, finite_of_heightBound_zero hc hb⟩
    | succ m ih =>
      obtain ⟨i, hi, hi'⟩ := cut hf hfin hc hb s
      have he : locus H (insert i s) = locus H s ∩ H i := by
        ext w
        simp [locus, and_comm]
      obtain ⟨t, ht, ht'⟩ := ih (insert i s) (he.symm ▸ hi') (he.symm ▸ hc.inter (hcl i))
      exact ⟨t, by rw [ht, Finset.card_insert_of_notMem hi]; omega, ht'⟩
  simpa using aux d ∅ (by simpa [locus] using heightBound_univ hd)

variable {P X : Type*} {d : ℕ}

/-- The marked evaluation map as a function of the curve and the marks. -/
def evaluate (u : T → P → X) (z : T × (Fin d → P)) : Fin d → X :=
  fun j => u z.1 (z.2 j)

/-- A nonempty finite fibre of marked evaluation. The finite exceptional set
accounts for all reparametrizations having the same reference image. -/
theorem finite_marked_fibre (u : T → P → X) (x : I → X) (hx : Function.Injective x)
    (w₀ : T) (h₀ : ∀ i, x i ∈ range (u w₀))
    (hcl : ∀ i, IsClosed {w | x i ∈ range (u w)})
    (hfin : ∀ w y, (u w ⁻¹' {y}).Finite)
    (hsame : {w | range (u w) = range (u w₀)}.Finite)
    (hdiff : ∀ w, range (u w) ≠ range (u w₀) →
      (range (u w) ∩ range (u w₀)).Finite)
    (hd : topologicalKrullDim T ≤ d) :
    ∃ y : Fin d → X, Function.Injective y ∧
      (evaluate u ⁻¹' {y}).Nonempty ∧ (evaluate u ⁻¹' {y}).Finite := by
  let H : I → Set T := fun i => {w | x i ∈ range (u w)}
  have hp (w : T) (hw : w ∉ {w | range (u w) = range (u w₀)}) :
      {i | w ∈ H i}.Finite :=
    ((hdiff w hw).preimage (hx.injOn)).subset fun i hi => ⟨hi, h₀ i⟩
  obtain ⟨s, hs, hloc⟩ := incidence_cuts hsame hp hcl hd
  let e : Fin d ≃ ↥s := (Finset.equivFinOfCardEq hs).symm
  let y : Fin d → X := x ∘ Subtype.val ∘ e
  refine ⟨y, hx.comp (Subtype.val_injective.comp e.injective), ?_, ?_⟩
  · choose p hp' using h₀
    exact ⟨(w₀, fun j => p (e j)), show evaluate u _ = y from funext fun j => hp' _⟩
  · apply Set.Finite.of_finite_fibers Prod.fst
    · apply hloc.subset
      rintro w ⟨⟨v, p⟩, hv, rfl⟩
      change evaluate u (v, p) = y at hv
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      refine ⟨p j, ?_⟩
      simpa [evaluate, y, hj] using congrFun hv j
    · intro w _
      have ht : {p : Fin d → P | ∀ j, p j ∈ u w ⁻¹' {y j}}.Finite :=
        Set.Finite.pi' fun j => hfin w (y j)
      apply (ht.image (Prod.mk w)).subset
      rintro ⟨v, p⟩ ⟨hv, hvw⟩
      change v = w at hvw
      subst v
      exact ⟨p, fun j => congrFun (show evaluate u (w, p) = y from hv) j, rfl⟩

section Dominance

variable {Z W : Type*} [TopologicalSpace Z] [IrreducibleSpace Z]

/-- A proper closed subset in finite dimension has strictly smaller dimension. -/
theorem dim_drop {D : ℕ} (hd : topologicalKrullDim Z ≤ D)
    {C : Set Z} (hc : IsClosed C) (hproper : C ≠ univ) :
    topologicalKrullDim C < D := by
  let U : IrreducibleCloseds Z := ⟨univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
  have hU : height U ≤ D := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_natCast]
    exact (height_le_krullDim U).trans hd
  refine krullDim_lt_coe_iff.mpr fun l => ?_
  let f := IrreducibleCloseds.map (Subtype.val : C → Z) continuous_subtypeVal
  have hf : StrictMono f :=
    IrreducibleCloseds.map_strictMono_of_isInducing .subtypeVal
  have hsub : (f l.last : Set Z) ⊆ C := by
    rw [show f = _ from rfl, IrreducibleCloseds.coe_map]
    exact closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact x.prop) hc
  have hlt : f l.last < U := by
    refine lt_of_le_not_ge (subset_univ _) fun h => hproper ?_
    exact (subset_univ _).antisymm ((show univ ⊆ (f l.last : Set Z) from h).trans hsub)
  exact ENat.natCast_lt_natCast.mp
    ((length_le_height_last.trans (height_le_height_apply_of_strictMono f hf _)).trans_lt
      (height_le_coe_iff.mp hU _ hlt))

variable [TopologicalSpace W] [T1Space W]

/-- The dimension-of-fibres inequality is an input from algebraic geometry.
A nonempty finite fibre then forces dominance when the target dimension
is at most the source dimension. -/
theorem dense_of_finite_fibre (f : W → Z) {D : ℕ}
    (htarget : topologicalKrullDim Z ≤ D)
    (hsource : (D : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (hfib : ∀ y ∈ range f, topologicalKrullDim W ≤
      topologicalKrullDim (closure (range f)) + topologicalKrullDim (f ⁻¹' {y}))
    {y : Z} (hne : (f ⁻¹' {y}).Nonempty) (hfin : (f ⁻¹' {y}).Finite) :
    DenseRange f := by
  have : DiscreteTopology ↥(f ⁻¹' {y}) := hfin.isDiscrete.to_subtype
  have hzero := topologicalKrullDim_zero_of_discreteTopology ↥(f ⁻¹' {y})
  obtain ⟨w, hw⟩ := hne
  have him := hsource.trans (hfib y ⟨w, hw⟩)
  apply dense_iff_closure_eq.mpr
  by_contra h
  exact (dim_drop htarget isClosed_closure h).not_ge
    (him.trans (add_le_of_nonpos_right hzero))

end Dominance

/-- Section 6, the dominance part of the one-curve argument. The two topologies
on the tuples are supplied explicitly, so they can be the Zariski topologies
on products of varieties. No product-topology assumption is made.

The hypotheses encode an infinite family of smooth points on the reference
curve, closed incidence, finite fibres of each parametrization, finite
ambiguity of parametrizations of the reference image, finite intersections
with distinct curves, the dimension bounds, and the fibre dimension theorem. -/
theorem dominant_evaluation
    [TopologicalSpace (T × (Fin d → P))] [T1Space (T × (Fin d → P))]
    [TopologicalSpace (Fin d → X)] [IrreducibleSpace (Fin d → X)]
    (u : T → P → X) (x : I → X) (hx : Function.Injective x)
    (w₀ : T) (h₀ : ∀ i, x i ∈ range (u w₀))
    (hcl : ∀ i, IsClosed {w | x i ∈ range (u w)})
    (hfin : ∀ w y, (u w ⁻¹' {y}).Finite)
    (hsame : {w | range (u w) = range (u w₀)}.Finite)
    (hdiff : ∀ w, range (u w) ≠ range (u w₀) →
      (range (u w) ∩ range (u w₀)).Finite)
    (hd : topologicalKrullDim T ≤ d)
    (htarget : topologicalKrullDim (Fin d → X) ≤ ↑(2 * d : ℕ))
    (hsource : ↑(2 * d : ℕ) ≤ topologicalKrullDim (T × (Fin d → P)))
    (hfib : ∀ y ∈ range (evaluate (d := d) u), topologicalKrullDim (T × (Fin d → P)) ≤
      topologicalKrullDim (closure (range (evaluate (d := d) u))) +
        topologicalKrullDim (evaluate u ⁻¹' {y})) :
    DenseRange (evaluate (d := d) u) := by
  obtain ⟨_, _, hne, hf⟩ := finite_marked_fibre u x hx w₀ h₀ hcl hfin hsame hdiff hd
  exact dense_of_finite_fibre _ htarget hsource hfib hne hf

section Normalization

open Polynomial

variable {K : Type*} [Field K]

/-- A nonconstant coordinate suffices to make a parametrization finite-to-one. -/
theorem finite_fibres_of_coordinate (v : K → X)
    (coord : X → K) (p : Polynomial K) (hp : 0 < p.natDegree)
    (he : ∀ z, coord (v z) = p.eval z) (y : X) :
    (v ⁻¹' {y}).Finite := by
  have hne : p - C (coord y) ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, natDegree_C] at hp
    exact (lt_irrefl _ hp)
  apply (finite_setOfPred_isRoot hne).subset
  intro z hz
  change v z = y at hz
  show (p - C (coord y)).eval z = 0
  rw [eval_sub, eval_C, ← he, hz, sub_self]

/-- A separating function for two curves, restricted to the reference curve,
gives a finite intersection by the univariate root bound. -/
theorem finite_inter_of_separator (v w : K → X) (g : X → K) (p : Polynomial K)
    (hp : p ≠ 0) (hv : ∀ z, g (v z) = p.eval z) (hw : ∀ z, g (w z) = 0) :
    (range w ∩ range v).Finite := by
  refine ((finite_setOfPred_isRoot hp).image v).subset ?_
  rintro _ ⟨⟨x, hx⟩, z, rfl⟩
  refine ⟨z, show p.eval z = 0 from ?_, rfl⟩
  rw [← hv, ← hx, hw]

omit [TopologicalSpace T] [NoetherianSpace T] [T1Space T] in
/-- Two hyperplane conditions at 0 and 1 leave only finitely many affine
reparametrizations of a fixed curve. The affine-change hypothesis is the
uniqueness of a normalization with the pole fixed. -/
theorem finite_same_image (u : T → K → X) (hu : Function.Injective u) (w₀ : T)
    (B₀ B₁ : Set X) (hb₀ : ∀ w, u w 0 ∈ B₀) (hb₁ : ∀ w, u w 1 ∈ B₁)
    (hf₀ : (u w₀ ⁻¹' B₀).Finite) (hf₁ : (u w₀ ⁻¹' B₁).Finite)
    (haff : ∀ w, range (u w) = range (u w₀) →
      ∃ a b : K, ∀ z, u w z = u w₀ (a * z + b)) :
    {w | range (u w) = range (u w₀)}.Finite := by
  let change (v : K × K) (z : K) := u w₀ ((v.2 - v.1) * z + v.1)
  refine (((hf₀.prod hf₁).image change).preimage hu.injOn).subset ?_
  intro w hw
  obtain ⟨a, b, h⟩ := haff w hw
  refine ⟨(b, a + b), ⟨?_, ?_⟩, ?_⟩
  · simpa [h] using hb₀ w
  · simpa [h] using hb₁ w
  · funext z
    simp only [change, add_sub_cancel_right, h]

/-- Dominance for normalized polynomial parametrizations. The additional
algebraic inputs are a nonconstant coordinate on each curve, a function
separating any other image from the reference, and the usual uniqueness
of normalization. The reference points can now be taken to be the entire
affine image because all the marked fibres of each single map are finite. -/
theorem dominant_normalized [Infinite K]
    [TopologicalSpace (T × (Fin d → K))] [T1Space (T × (Fin d → K))]
    [TopologicalSpace (Fin d → X)] [IrreducibleSpace (Fin d → X)]
    (u : T → K → X) (hu : Function.Injective u) (w₀ : T)
    (hcl : ∀ x ∈ range (u w₀), IsClosed {w | x ∈ range (u w)})
    (hcoord : ∀ w, ∃ (g : X → K) (p : Polynomial K),
      0 < p.natDegree ∧ ∀ z, g (u w z) = p.eval z)
    (hsep : ∀ w, range (u w) ≠ range (u w₀) → ∃ (g : X → K) (p : Polynomial K),
      p ≠ 0 ∧ (∀ z, g (u w₀ z) = p.eval z) ∧ ∀ z, g (u w z) = 0)
    (B₀ B₁ : Set X) (hb₀ : ∀ w, u w 0 ∈ B₀) (hb₁ : ∀ w, u w 1 ∈ B₁)
    (hf₀ : (u w₀ ⁻¹' B₀).Finite) (hf₁ : (u w₀ ⁻¹' B₁).Finite)
    (haff : ∀ w, range (u w) = range (u w₀) →
      ∃ a b : K, ∀ z, u w z = u w₀ (a * z + b))
    (hd : topologicalKrullDim T ≤ d)
    (htarget : topologicalKrullDim (Fin d → X) ≤ ↑(2 * d : ℕ))
    (hsource : ↑(2 * d : ℕ) ≤ topologicalKrullDim (T × (Fin d → K)))
    (hfib : ∀ y ∈ range (evaluate (d := d) u), topologicalKrullDim (T × (Fin d → K)) ≤
      topologicalKrullDim (closure (range (evaluate (d := d) u))) +
        topologicalKrullDim (evaluate u ⁻¹' {y})) :
    DenseRange (evaluate (d := d) u) := by
  have hf (w : T) (y : X) : (u w ⁻¹' {y}).Finite := by
    obtain ⟨g, p, hp, he⟩ := hcoord w
    exact finite_fibres_of_coordinate _ g p hp he y
  have hinf : (range (u w₀)).Infinite := by
    intro hc
    apply (infinite_univ (α := K))
    exact Set.Finite.of_finite_fibers (u w₀) (by rwa [image_univ])
      (fun y _ => (hf _ y).subset inter_subset_right)
  have : Infinite ↥(range (u w₀)) := hinf.to_subtype
  refine dominant_evaluation u (fun x : range (u w₀) => x.val) Subtype.val_injective
    w₀ (fun i => i.prop) (fun i => hcl _ i.prop) hf
    (finite_same_image u hu w₀ B₀ B₁ hb₀ hb₁ hf₀ hf₁ haff) ?_ hd htarget hsource hfib
  intro w hw
  obtain ⟨g, p, hp, hv, he⟩ := hsep w hw
  exact finite_inter_of_separator _ _ g p hp hv he

end Normalization


end ModularHyperbolas.Interpolation
