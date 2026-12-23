module

public import BoxMoments.Cycles.Layout

/-!
# A singleton in one of the three restricted lists

The last addition is injective on the occupied pairs when the
last input is fixed. The remaining estimate is precisely a pair bound.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Cycles

open Finset Triples Adelic Pairing

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ}
  {E : Finset Point} {H : Index → ℕ} {u : Index → ℤ} {ε A K : ℝ} {k : Index}

theorem constant_bound (c : Index → ZMod q)
    (hx : ∀ x ∈ E, ∀ y ∈ E, x k = y k) (he : E ⊆ box s)
    (V : ZMod q → ℂ) (w : ℤ → ℂ) :
    profNorm (occupied E c k) (merge (c k)) (pairWeight V w) ≤
      twoNorm univ V * twoNorm (s k) w := by
  rw [← pair_norm]
  have ht : occupied E c k ⊆ univ ×ˢ s k := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨mem_univ _,mem_box.mp (he hx) k⟩
  refine (profNorm_count _ _ (le_refl (1:ℝ)) ?_ ht).trans_eq (one_mul _)
  intro a
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro x hx' y hy'
  obtain ⟨hi,hj⟩ := mem_filter.mp hx'
  obtain ⟨hr,hs⟩ := mem_filter.mp hy'
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hr
  have hh := hj.trans hs.symm
  have hl := hx X hX Y hY
  simp only [merge,hl,add_left_inj] at hh
  exact Prod.ext hh hl

theorem fixed_bound (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hE : E ⊆ box s) (h : ∀ J, size H J ≤ modulus c J)
    (hx : ∀ x ∈ E, ∀ y ∈ E, x k = y k) (he : 0 ≤ ε)
    (hA : 1 ≤ A) (hb : PairsAt ε A) (hk : 0 ≤ K) (ht : A * volume H ^ ε ≤ K^2)
    (w : Index → ℤ → ℂ) :
    profNorm E (part c univ) (tensor w) ≤ K * √(weightMass s w) := by
  obtain ⟨i,j,hij,hpair⟩ := pair_exists k
  let z := target (reciprocal (c i)) (reciprocal (c j))
  let V := profile (s i ×ˢ s j) z (absolute (pairWeight (w i) (w j)))
  have hp : mass univ V ≤ K^2 * (mass (s i) (w i) * mass (s j) (w j)) := by
    have hy := hb q _ _ _ _ (pair_within hij hpair hh h) _ _ _ (hs i) _ (hs j)
      (absolute (w i)) (absolute (w j))
    rw [moment_eq,← pair_absolute,mass_absolute,mass_absolute] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by unfold vol₂; positivity) (pair_volume hij hpair hh) he)
      (zero_le_one.trans hA)).trans ht) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)))
  refine ((grouped hij hpair hE c w).trans (constant_bound c hx hE V (w k))).trans ?_
  apply (sq_le_sq₀ (mul_nonneg (twoNorm_nonneg _ _) (twoNorm_nonneg _ _))
    (mul_nonneg hk (Real.sqrt_nonneg _))).mp
  rw [mul_pow,mul_pow,twoNorm_sq,twoNorm_sq,Real.sq_sqrt (weightMass_nonneg _ _),
    weightMass,prod_three hij hpair,← mul_assoc (K^2)]
  exact mul_le_mul_of_nonneg_right hp (mass_nonneg _ _)

end BoxMoments.Cycles
