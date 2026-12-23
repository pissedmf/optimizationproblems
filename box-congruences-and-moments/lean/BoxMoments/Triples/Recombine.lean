module

public import BoxMoments.Triples.Strata

/-!
# Assigning each collision to one reading
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic BoxMoments.RationalData

namespace BoxMoments.Triples

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {H : Index → ℕ} {s : Index → Finset ℤ}
  {u : Index → ℤ} {A K ε : ℝ}

theorem accepted (hf : modulus c univ = q) (h : Uniform c s)
    (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i : ZMod q))
    (hM : volume H * loss (indices c) ≤ q) :
    ∀ e ∈ equalPairs (box s) (part c univ), ∃ r, exchange r e ∈
      equalPairs (good (signed (sign r) c) H s) (part (signed (sign r) c) univ) := by
  rw [volume,← size_cast] at hM
  intro e he
  obtain ⟨r,hr⟩ := choose_reading hf h hu he hM
  obtain ⟨⟨hx,hy⟩,heq⟩ := mem_equalPairs.mp (exchange_collision r he)
  refine ⟨r,mem_equalPairs.mpr ⟨⟨mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hy,?_⟩⟩,heq⟩⟩
  · rw [signed_amount]
    exact hr
  · rw [signed_amount,orders,← heq]
    exact hr

theorem split_collision (hf : modulus c univ = q) (h : Uniform c s)
    (hu : ∀ x ∈ box s, ∀ i, IsUnit (x i : ZMod q))
    (hM : volume H * loss (indices c) ≤ q) (w : Index → ℤ → ℂ) {B : ℝ}
    (hp : ∀ r, profileMass (good (signed (sign r) c) H s) (signed (sign r) c)
      (fun i => absolute (w i)) ≤ B) :
    mixed s (fun i => reciprocal (c i)) w ≤ 4 * B := by
  let E := equalPairs (box s) (part c univ)
  choose! l hl using accepted hf h hu hM
  rw [mixed_profile]
  refine (mass_le_cross (box s) (part c univ) (tensor w)).trans ?_
  change cross E _ _ ≤ _
  rw [cross,← sum_fiberwise E l]
  have hcard : (4:ℝ) * B = ∑ _ : Reading, B := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num
  rw [hcard]
  apply sum_le_sum
  intro r _
  let d := signed (sign r) c
  let F := fibre E l r
  have hs : F.image (exchange r) ⊆ equalPairs (good d H s) (part d univ) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    have ht := hl x hx
    rw [hr] at ht
    exact ht
  change cross F (tensor w) (tensor w) ≤ _
  rw [← exchange_weight r]
  refine (cross_mono hs _ _).trans ?_
  rw [cross_eq_collisions,← absolute_identity,← tensor_absolute]
  exact hp r

def priceFactor (q : ℕ) : ℝ := ((2:ℝ)^q.primeFactors.card)^3 * 4 * (q.divisors.card:ℝ)^16

theorem small_joint (hb : EnergyBound 3 2 ε K) (hq : 1 < q) (hf : modulus c univ = q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (u i) (H i))
    (h : ∀ J, size H J ≤ modulus c J) (hM : volume H * loss (indices c) ≤ q)
    (he : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A) (w : Index → ℤ → ℂ) :
    mixed s (fun i => reciprocal (c i)) w ≤
      priceFactor q * (constant A K * volume H ^ ε) * weightMass s w := by
  let B := (q.divisors.card:ℝ)^16 * (constant A K * volume H ^ ε)
  have hB := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) q.divisors.card) 16)
    (mul_nonneg (zero_le_one.trans (constant_one hA K)) (Real.rpow_nonneg (volume_nonneg H) ε))
  refine (mixed_combine s _ w (colours c) (B := 4 * B) ?_).trans ?_
  · intro v _
    let V := piece s (colours c) v
    have hsub (i : Index) : V i ⊆ units q (u i) (H i) := (piece_subset _ _ _ i).trans (hs i)
    rw [mul_assoc]
    refine split_collision hf (uniform_piece c s v) (on_units hsub) hM w ?_
    intro r
    have h' : ∀ J, size H J ≤ modulus (signed (sign r) c) J := by rwa [signed_modulus]
    have hh' := good_mass hb hq hh hsub h' he hA hp (fun i => absolute (w i))
    rw [weightMass_absolute,← mul_assoc] at hh'
    exact hh'
  · have hcard : ((box (labels s (colours c))).card:ℝ) ≤ ((2:ℝ)^q.primeFactors.card)^3 := by
      rw [card_box]
      have ht := label_count s (colours c)
      rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin] at ht
      exact_mod_cast ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by norm_num) hB)) (weightMass_nonneg _ _)).trans_eq ?_
    unfold priceFactor
    ring

end BoxMoments.Triples
