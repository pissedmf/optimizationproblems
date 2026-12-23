module

public import BoxMoments.Triples.Pair

/-!
# The complementary input bound

Both the fixed-order case and the large-conductor case use this estimate.
The hypotheses only require annihilators, not exact orders.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.Pairing

namespace BoxMoments.Triples

variable {q d t D : ℕ} [NeZero q] {s : Index → Finset ℤ} {H : Index → ℕ}
  {u : Index → ℤ} {c : Index → ZMod q} {E : Finset Point} {k : Index} {A ε : ℝ}

theorem remaining (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hE : E ⊆ box s) (h : ∀ J, size H J ≤ modulus c J)
    (hd : ∀ x ∈ E, d • part c (others k) x = 0) (ht : ∀ x ∈ E, t • part c univ x = 0)
    (hpos : 1 ≤ D) (hD : H k ≤ D * third c k d t) (he : 0 ≤ ε)
    (hA : 1 ≤ A) (hb : PairsAt ε A) (w : Index → ℤ → ℂ) :
    profileMass E c w ≤ (D:ℝ)^2 * A * volume H ^ ε * weightMass s w := by
  obtain ⟨i,j,hij,hpair⟩ := pair_exists k
  let z := target (reciprocal (c i)) (reciprocal (c j))
  let V := profile (s i ×ˢ s j) z (absolute (pairWeight (w i) (w j)))
  have hp : mass univ V ≤ A * volume H ^ ε * (mass (s i) (w i) * mass (s j) (w j)) := by
    have hx := hb q _ _ _ _ (pair_within hij hpair hh h) _ _ _ (hs i) _ (hs j)
      (absolute (w i)) (absolute (w j))
    rw [moment_eq,← pair_absolute,mass_absolute,mass_absolute] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by unfold vol₂; positivity) (pair_volume hij hpair hh) he)
      (zero_le_one.trans hA)) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)))
  have hm : profNorm (occupied E c k) (merge (c k)) (pairWeight V (w k)) ≤
      D * (twoNorm univ V * twoNorm (s k) (w k)) := by
    apply merged_profile (d := d) (t := t) (hs k) _ _ _ hpos hD
    · intro e h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_box.mp (hE hx) k
    · intro e h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact hd x hx
    · intro e h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      simpa only [merge,split_sum c k] using ht x hx
  have hnorm := (grouped hij hpair hE c w).trans hm
  have hsq := pow_le_pow_left₀ (profNorm_nonneg _ _ _) hnorm 2
  rw [profNorm,twoNorm_sq,mul_pow,mul_pow,twoNorm_sq,twoNorm_sq] at hsq
  have ha : profileMass E c w ≤ mass univ (profile E (part c univ) (absolute (tensor w))) :=
    sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (profile_le_absolute _ _ _ _) _
  refine ha.trans (hsq.trans ?_)
  rw [weightMass,prod_three hij hpair]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (mass_nonneg _ _))
    (sq_nonneg (D : ℝ))).trans_eq ?_
  ring

theorem failure {f : Shape} (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (hE : E ⊆ box s) (h : ∀ J, size H J ≤ modulus c J) (hpos : 1 ≤ D)
    (hf : ∀ x ∈ E, orders c x = f) (hfull : size H univ ≤ D * amount c univ (f univ))
    (hpair : amount c (others k) (f (others k)) < size H (others k))
    (he : 0 ≤ ε) (hA : 1 ≤ A) (hb : PairsAt ε A) (w : Index → ℤ → ℂ) :
    profileMass E c w ≤ (D:ℝ)^2 * A * volume H ^ ε * weightMass s w := by
  rcases E.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · have hm := weightMass_nonneg s w
    have hv := volume_nonneg H
    have hA' := zero_le_one.trans hA
    rw [show profileMass ∅ c w = 0 by simp [profileMass,mass,profile,fibre]]
    positivity
  have hsplit := amount_split (c := c) (on_units hs x (hE hx)) k
  rw [hf x hx] at hsplit
  have hh' : H k ≤ D * third c k (f (others k)) (f univ) := by
    apply Nat.le_of_mul_le_mul_left _ ((amount_pos c _ _).trans hpair)
    rw [size_split]
    refine hfull.trans ((Nat.mul_le_mul_left _ hsplit).trans ?_)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_right _ hpair.le
  have hk (J : Finset Index) (y : Point) (hy : y ∈ E) : f J • part c J y = 0 := by
    rw [← hf y hy,orders,addOrderOf_nsmul_eq_zero]
  exact remaining hh hs hE h (hk _) (hk _) hpos hh' he hA hb w

end BoxMoments.Triples
