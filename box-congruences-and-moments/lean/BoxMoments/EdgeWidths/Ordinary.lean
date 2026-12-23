module

public import BoxMoments.EdgeWidths.Low

/-!
# Collision assignments when some reading costs at most two
-/

@[expose] public section

noncomputable section

namespace BoxMoments.EdgeWidths

open Finset Triples Adelic Cycles Reductions Conflicts RationalData

variable {q : ℕ} [NeZero q] {c : Index → ZMod q} {s : Index → Finset ℤ} {H : Index → ℕ}
  {z : Index → ℤ} {F : Finset Copies} {K L ε A : ℝ}

theorem accepted (he : F ⊆ equalPairs (box s) (part c univ))
    (hf : ∀ e ∈ F, ¬Costly c e) (h : ∀ J, size H J ≤ modulus c J) :
    ∀ e ∈ F, ∃ t, exchange t e ∈
      equalPairs (good (signed (sign t) c) H s) (part (signed (sign t) c) univ) := by
  intro e hx
  have ht := hf _ hx
  unfold Costly at ht
  push Not at ht
  obtain ⟨t,ht⟩ := ht
  have hr : size H univ ≤ 2 * amount c univ (addOrderOf (read c e t)) :=
    (h univ).trans ((spent c e t).symm.le.trans (Nat.mul_le_mul_right _ ht))
  obtain ⟨⟨ha,hb⟩,heq⟩ := mem_equalPairs.mp (exchange_collision t (he hx))
  refine ⟨t,mem_equalPairs.mpr ⟨⟨mem_filter.mpr ⟨ha,?_⟩,mem_filter.mpr ⟨hb,?_⟩⟩,heq⟩⟩
  · rw [signed_amount]
    exact hr
  rw [signed_amount,orders,← heq]
  exact hr

theorem ordinary (hb : EnergyBound 3 2 ε L) (hq : 1 < q)
    (hh : ∀ i, 0 < H i) (hs : ∀ i, s i ⊆ units q (z i) (H i))
    (h : ∀ J, size H J ≤ modulus c J)
    (he : F ⊆ equalPairs (box s) (part c univ)) (hf : ∀ e ∈ F, ¬Costly c e)
    (hε : 0 ≤ ε) (hA : 1 ≤ A) (hp : PairsAt ε A)
    (hk : constant A L * volume H ^ ε ≤ K^2) (w : Index → ℤ → ℂ) :
    cross F (tensor w) (tensor w) ≤ 4 * ((q.divisors.card:ℝ)^16 * (K^2 * weightMass s w)) := by
  apply four F w (accepted he hf h)
  intro t E hE ht
  let d := signed (sign t) c
  have hm : E.image (exchange t) ⊆ equalPairs (good d H s) (part d univ) := by
    intro e hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact ht b hb
  have hw : ∀ J, size H J ≤ modulus d J := by unfold d; rwa [signed_modulus]
  have hh' := good_mass hb hq hh hs hw hε hA hp (fun i => absolute (w i))
  rw [weightMass_absolute] at hh'
  refine (cross_mono hm _ _).trans ?_
  rw [cross_eq_collisions,← absolute_identity,← tensor_absolute]
  exact hh'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
    (weightMass_nonneg _ _)) (by positivity))

end BoxMoments.EdgeWidths
