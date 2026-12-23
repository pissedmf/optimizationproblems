module

public import BoxMoments.Positivity.Maximum
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Passing from strict separation to one covering curve

Translate a compact convex hull in the ample direction and approach
the first translate containing a big point. Just above that threshold,
maximize the volume on the translate. A fixed backward step then has
zero volume, and the uniform intersection estimates apply.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity.Data

variable {d : ℕ} {E : Set (V d)} {C : Set (Test d)} (P : Data E C)
    {I : Type*} [Finite I]

def shifts (K : Set (V d)) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ D ∈ K, 0 < P.vol (D + t • P.A)}

theorem threshold {K : Set (V d)} (hK : K.Nonempty)
    (f : Test d) (hf : ∀ z ∈ E, 0 ≤ f z) {u : ℝ} (hu : u < 0)
    (ha : ∀ z ∈ K, f z < u) :
    ∃ t ∈ P.shifts K, ∃ h : ℝ, 0 ≤ h ∧ 2 * ((P.p:ℝ)+1) * h ≤ t ∧
      0 ≤ t-h ∧ t-h ∉ P.shifts K := by
  obtain ⟨D,hD⟩ := hK
  obtain ⟨t₀,ht₀,hv⟩ := P.absorbs D
  have ne : (P.shifts K).Nonempty := ⟨t₀,ht₀,D,hD,hv⟩
  let τ := -u / (|f P.A|+1)
  have hp : 0 < τ := div_pos (neg_pos.mpr hu) (by positivity)
  have lb : ∀ t ∈ P.shifts K, τ ≤ t := by
    rintro t ⟨ht,x,hx,h⟩
    have hw := hf _ (P.big _ h)
    rw [map_add,map_smul,smul_eq_mul] at hw
    apply (div_le_iff₀ (by positivity : 0 < |f P.A|+1)).mpr
    linarith [ha x hx,mul_le_mul_of_nonneg_left (le_abs_self (f P.A)) ht]
  let h := τ / (2 * ((P.p:ℝ)+1))
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨t,ht,he⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ hh)
  have le : 2 * ((P.p:ℝ)+1) * h ≤ t := by
    unfold h
    rw [mul_div_cancel₀ _ (by positivity)]
    exact lb t ht
  refine ⟨t,ht,h,hh.le,le,by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.p) hh.le],?_⟩
  intro not_lt
  have hlo := csInf_le (show BddBelow (P.shifts K) from ⟨τ,fun _ ha => lb _ ha⟩) not_lt
  linarith

include P in
theorem separated (Z : I → V d) (f : Test d) (hf : ∀ z ∈ E, 0 ≤ f z)
    {u : ℝ} (hu : u < 0) (ha : ∀ z ∈ convexHull ℝ (Set.range Z), f z < u) :
    ∃ c ∈ C, ∀ i, c (Z i) < 0 := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    obtain ⟨t,_,hv⟩ := P.absorbs 0
    obtain ⟨m,_⟩ := P.fujita _ hv 1 one_pos
    exact ⟨m.c,m.member,fun i => isEmptyElim i⟩
  | inr h =>
    let K := convexHull ℝ (Set.range Z)
    have mem (i : I) : Z i ∈ K := subset_convexHull ℝ _ (Set.mem_range_self i)
    have ne : K.Nonempty := ⟨_,mem h.some⟩
    obtain ⟨t,⟨_,D,hD,hv⟩,a,ha',ht,hh,hz⟩ := P.threshold ne f hf hu ha
    have hc : Continuous (fun x => P.vol (x+t • P.A)) :=
      P.continuous.comp (continuous_id.add continuous_const)
    obtain ⟨x,hx,hmax⟩ := ((Set.finite_range Z).isCompact_convexHull ℝ).exists_isMaxOn ne
      hc.continuousOn
    have hp : 0 < P.vol (x+t • P.A) := hv.trans_le (hmax hD)
    apply P.at_maximum Z ha' ht _ hp
    · intro i s hs h₁
      have e : (1-s) • (x+t • P.A) + s • (Z i+t • P.A) =
          (1-s) • x + s • Z i + t • P.A := by
        simp only [smul_add,sub_smul,one_smul]
        abel
      rw [e]
      exact hmax (convex_convexHull ℝ _ hx (mem i) (sub_nonneg.mpr h₁) hs (by ring))
    · rw [add_sub_assoc, ← sub_smul]
      exact le_of_not_gt (fun hpos => hz ⟨hh,x,hx,hpos⟩)

end BoxMoments.Positivity.Data
