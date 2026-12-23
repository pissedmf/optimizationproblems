module

public import BoxMoments.Pairing.FromProfiles
public import BoxMoments.Pairing.Allocate

/-!
# The strict two-list estimate

The restricted profile is only required at the initial class modulus.
The two separate exponent losses, for the cells and for the profiles,
are combined before changing the size of the modulus.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

def Profiles : Prop :=
  ∀ γ η : ℝ, 0 < γ → γ < 1/4 → 0 < η →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
    H ≤ addOrderOf c → K ≤ addOrderOf d → vol₂ H K ≤ (q : ℝ)^(1-γ) →
    ∀ a b : ℤ, LocalEstimate (units q a H) (units q b K) c d (C * (q : ℝ)^η)

def StrictBoxes : Prop :=
  ∀ γ ε : ℝ, 0 < γ → γ < 1/4 → 0 < ε →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
    H ≤ addOrderOf c → K ≤ addOrderOf d → vol₂ H K ≤ (q : ℝ)^(1-γ) →
    BoxBound c d H K (C * (q : ℝ)^ε)

theorem strict_boxes (h : Profiles) : StrictBoxes := by
  intro γ ε hg hg' he
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hc⟩ := h _ _ hg hg' hδ
  obtain ⟨D,hD,hd⟩ := overhead_subpower hδ
  refine ⟨D*C^2, one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hC), ?_⟩
  intro q inst hq c d H K hf hh hk hm hn hv
  have hq' : 0 < q := NeZero.pos _
  have heq : overhead q * (C * (q : ℝ)^(ε/3))^2 ≤ D*C^2 * (q : ℝ)^ε := by
    refine (mul_le_mul_of_nonneg_right (hd q hq') (sq_nonneg _)).trans_eq ?_
    rw [show (q : ℝ)^ε = ((q : ℝ)^(ε/3))^3 by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show ε/3 * (↑(3 : ℕ) : ℝ) = ε by norm_num]]
    ring
  refine BoxBound.mono ?_ heq
  intro a b s hs t ht w v
  exact profiles_to_tile hf hs ht (fun _ hx => (mem_units.mp (hs hx)).2)
    (fun _ hy => (mem_units.mp (ht hy)).2)
    (hc q hq _ _ _ _ hf hh hk hm hn hv a b)
    (hc q hq _ _ _ _ hf.neg hh hk hm (by rwa [addOrderOf_neg]) hv a b) w v

end BoxMoments.Pairing
