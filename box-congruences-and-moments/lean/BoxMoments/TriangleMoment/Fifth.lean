module

public import BoxMoments.TriangleMoment.Small

/-!
# Proposition 13.1 on a prescribed colour class

The modulus is the joint conductor. The event is an arbitrary subset
of the nonnegative contribution in the statement, with no choice of
positions for the two deeper edges required in advance.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.TriangleMoment

open Finset Filter Triples Adelic Cycles Conflicts EdgeWidths Patch

variable {γ ε C : ℝ}

def Fifth (γ ε C : ℝ) :=
  ∀ (q : ℕ) [NeZero q] (c : Index → ZMod q) (N : Powers) (D : Layout)
    (H : Index → ℕ) (z : Index → ℤ) (s : Index → Finset ℤ),
    N.Orders D (indices c) → q = N.Q → Five N → (∀ i, 0 < H i) →
    (∀ i, H i ≤ indices c i) → Margin H γ q →
    (∀ i, s i ⊆ units q (z i) (H i)) → Uniform c s →
    ∀ F ⊆ equalPairs (box s) (part c univ), (∀ e ∈ F, TwoDeep N c e) →
    ∀ w : Index → ℤ → ℂ, cross F (tensor w) (tensor w) ≤ C * (q:ℝ)^ε * weightMass s w

theorem fifth (hi : ∀ d, IntegralSupply d) (ht : Pairing.TwoLists)
    (hg : 0 < γ) (he : 0 < ε) : ∃ C, 1 ≤ C ∧ Fifth γ ε C := by
  obtain ⟨A,ha,hp⟩ := pairs_at ht he
  have hl : 0 < min γ 1 := lt_min hg zero_lt_one
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (supply hi hp ha le_rfl he hl (min_le_right _ _))
  let C := max (Q:ℝ) (24*A)
  have hc : 24*A ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro q inst c N D H z s hm hq hb hh hw hv hs hu F hF hf w
  have hn : 1 ≤ q := NeZero.pos q
  by_cases hlq : q < Q
  · exact minor hs hF hg he hv ((Nat.cast_le.mpr hlq.le).trans (le_max_left _ _)) w
  have hm' : size H univ ≤ N.Q := by
    rw [← hq]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [size_cast]
    exact hv.volume_le hn hg
  have hv' : Margin H (min γ 1) q :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hn) (min_le_left _ _)) (volume_nonneg H)).trans hv
  obtain ⟨G,k,K,ht',h₁,h₂,hK⟩ := hQ q (le_of_not_gt hlq) H hh hv'
  refine (two_deep hm hq hb ht' h₁ h₂ hs (capacities hm hh hw hm') hu hF hf w).trans ?_
  rw [hK,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (weightMass_nonneg _ _)

end BoxMoments.TriangleMoment
