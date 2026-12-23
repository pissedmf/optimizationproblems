module

public import BoxMoments.TriangleMoment.Supply

/-!
# Singleton capacities and bounded moduli
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {H : Index → ℕ} {z : Index → ℤ} {γ ε C : ℝ} {N : Powers} {D : Layout}
  {F : Finset Copies}

omit [NeZero q] in
theorem capacities (hm : N.Orders D (indices c)) (hh : ∀ i, 0 < H i)
    (hw : ∀ i, H i ≤ indices c i) (hv : size H univ ≤ N.Q) :
    ∀ J, size H J ≤ modulus c J := by
  intro J
  rcases subset_cases J with rfl|⟨i,rfl⟩|⟨i,rfl⟩|rfl
  · simp [size,modulus]
  · simpa [size,modulus,indices] using hw i
  · exact ((size_mono hh _).trans hv).trans_eq (hm.all_pairs i).symm
  exact hv.trans_eq hm.full.symm

omit [NeZero q] in
theorem small (hs : ∀ i, s i ⊆ units q (z i) (H i)) (he : F ⊆ box s ×ˢ box s)
    (w : Index → ℤ → ℂ) :
    cross F (tensor w) (tensor w) ≤ volume H * weightMass s w := by
  have hc : ((box s).card:ℝ) ≤ volume H := by
    rw [volume,← size_cast,card_box]
    refine Nat.cast_le.mpr (prod_le_prod ?_)
    intro i _
    exact (card_le_card ((hs i).trans (units_subset _ _ _))).trans_eq (card_interval _ _)
  refine (cross_mono he _ _).trans ?_
  rw [cross_product,← sq]
  have ht : (∑ x ∈ box s, ‖tensor w x‖)^2 ≤ ((box s).card:ℝ) * mass (box s) (tensor w) := by
    simpa [mass] using sum_mul_sq_le_sq_mul_sq (box s) (fun _ => (1:ℝ)) (fun x => ‖tensor w x‖)
  rw [tensor_mass] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hc (weightMass_nonneg _ _))

theorem minor (hs : ∀ i, s i ⊆ units q (z i) (H i)) (he : F ⊆ equalPairs (box s) (part c univ))
    (hg : 0 < γ) (hε : 0 < ε) (hv : Margin H γ q) (hc : (q:ℝ) ≤ C)
    (w : Index → ℤ → ℂ) :
    cross F (tensor w) (tensor w) ≤ C * (q:ℝ)^ε * weightMass s w := by
  have hq : 1 ≤ q := NeZero.pos q
  have hq' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  refine (small hs (he.trans (filter_subset _ _)) w).trans ?_
  exact mul_le_mul_of_nonneg_right (((hv.volume_le hq hg).trans hc).trans
    (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans hc) (Real.one_le_rpow hq' hε.le)))
      (weightMass_nonneg _ _)

end BoxMoments.TriangleMoment
