module

public import BoxMoments.Secants.Sparse

/-!
# The two parts of the sixth-power profile

The points without a mate cost √2 by the digit test. Those with a
mate cost four by the two degree bounds on the graph.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Secants

open Pairing

variable {q p r H K : ℕ} [NeZero q] {a b : ℤ} {c d : ZMod q} {E F : Points}
  {s t : Finset ℤ}

theorem singles (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hf : F ⊆ E) (hn : ∀ x ∈ F, ¬ Paired p r c d E x) (u : ZMod q) :
    (fibre F (phase c d) u).card ≤ 2 := by
  have h : fibre F (phase c d) u ⊆ E := (filter_subset _ _).trans hf
  refine P.single U.digit h (fun _ hx => (mem_filter.mp hx).2) ?_
  intro x hx y hy hs
  by_contra he
  have hh := (P.classes x (h hx) y (h hy)).weaken (show p^2 ∣ base p r from dvd_mul_right _ _)
  rw [← pow_succ] at hs
  exact hn x (mem_filter.mp hx).1 ⟨y,h hy,Ne.symm he,
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,hh.product hs (U.cop.pow 2 3)⟩

theorem paired (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hf : F ⊆ E) (hm : ∀ x ∈ F, Paired p r c d E x)
    (he : E ⊆ s ×ˢ t) (w v : ℤ → ℂ) :
    profNorm F (phase c d) (pairWeight w v) ≤ 4 * (twoNorm s w * twoNorm t v) := by
  have hg := sparse U P hf hm
  rw [← one_mul (4:ℝ)]
  refine graph_profile _ w v (by norm_num) hg (by norm_num) ?_
  intro i j
  let M := testMod p r
  let V := fibre F (Prod.map (residue M) (residue M)) (i,j)
  have hc : ∀ u, ((fibre V (phase c d) u).card:ℝ) ≤ 1 := by
    intro u
    apply Nat.cast_le_one.mpr
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx,ux⟩ := mem_filter.mp hx
    obtain ⟨hy,uy⟩ := mem_filter.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have hw := hx'.trans hy'.symm
    exact P.unique (hf hx) (hf hy) (ux.trans uy.symm) (U.unique_side P.area)
      ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst hw),
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd hw)⟩
  have h := pair_count (graph_cell (f := residue M) (g := residue M) (hf.trans he) i j)
    (by norm_num) hc w v
  rwa [Real.sqrt_one] at h

theorem sixth_estimate (U : Sixth p r q) (hc : IsUnit c) (hd : IsUnit d)
    (hv : H*K ≤ q) (a b : ℤ) :
    EstimateAt (units q a H) (units q b K) c d (p^2) (r^2) (√2+4) := by
  classical
  intro s hs t ht hi hj E he w v
  rw [(U.cop.pow 2 2).lcm_eq_mul] at hi hj
  have P := panel_of_level hc hd hv U.base_dvd U.linear hs ht hi hj he
  let F := E.filter (Paired p r c d E)
  have hf : F ⊆ E := filter_subset _ _
  have hp := paired U P hf (fun _ hx => (mem_filter.mp hx).2) (he.trans (filter_subset _ _)) w v
  have hn : ∀ x ∈ E \ F, ¬ Paired p r c d E x := by
    intro x hx h
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hh : ∀ u, ((fibre (E \ F) (phase c d) u).card:ℝ) ≤ 2 := fun u => by
    exact_mod_cast singles U P sdiff_subset hn u
  have hu := pair_count (sdiff_subset.trans (he.trans (filter_subset _ _))) (by norm_num) hh w v
  have h := profNorm_union (phase c d) (pairWeight w v) (E \ F) F
  rw [sdiff_union_of_subset hf] at h
  rw [add_mul]
  exact h.trans (add_le_add hu hp)

end BoxMoments.Secants
