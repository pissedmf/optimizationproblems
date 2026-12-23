module

public import BoxMoments.Separate.Profile
public import BoxMoments.Patches.Values
public import BoxMoments.Pairing.Short

/-!
# The strict two-list estimate with separate coordinate costs

The inputs are the integral patch theorem in dimension two and a
strict bound on the volume multiplied by the explicit local losses.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Patch

variable {q H K A : ℕ} {γ ε : ℝ}

theorem strict_product (L : ℕ) (hq : 1 < q) (ha : 2*(A : ℝ)^2 < (q : ℝ)^γ)
    (hv : vol₂ H K * L ≤ (q : ℝ)^(1-γ)) :
    A^2*(H*K)*L*2 < q := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have he : (A : ℝ)^2*(H*K:ℝ)*L*2 < q := by
    calc
      _ = (2*(A : ℝ)^2)*(vol₂ H K * L) := by unfold vol₂; ring
      _ ≤ (2*(A : ℝ)^2)*(q : ℝ)^(1-γ) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ < (q : ℝ)^γ*(q : ℝ)^(1-γ) := mul_lt_mul_of_pos_right ha (by positivity)
      _ = q := by rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_one]
  exact_mod_cast he

theorem strict_boxes (hb : IntegralSupply 2) (hg : 0 < γ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
      H ≤ addOrderOf c → K ≤ addOrderOf d →
      vol₂ H K * extra c d ≤ (q : ℝ)^(1-γ) →
      BoxBound c d H K (C * (q : ℝ)^ε) := by
  have hz : 0 < ε/2 := by positivity
  obtain ⟨D,A,N,hN⟩ := alternatives hb hg hz
  obtain ⟨M,hM⟩ := power_threshold hg (2*(A : ℝ)^2)
  obtain ⟨C,hC,hc⟩ := overhead_subpower hz
  let P := max N M
  let F := max 1 (P : ℝ)
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨C*F^2,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hF),?_⟩
  intro q inst hq c d H K hf hh hk hm hn hv
  have hq' : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hp := zero_lt_one.trans_le hq'
  have hε := Real.one_le_rpow hq' hz.le
  have hL : (1 : ℝ) ≤ extra c d := Nat.one_le_cast.mpr (extra_pos c d)
  have hv' : vol₂ H K ≤ (q : ℝ)^(1-γ) :=
    (le_mul_of_one_le_right (zero_le_one.trans (vol_ge_one hh hk)) hL).trans hv
  have big : overhead q * (F^2 * (q : ℝ)^(ε/2)) ≤ C*F^2 * (q : ℝ)^ε := by
    refine (mul_le_mul_of_nonneg_right (hc q (NeZero.pos _)) (by positivity)).trans_eq ?_
    rw [show (q : ℝ)^ε = (q : ℝ)^(ε/2) * (q : ℝ)^(ε/2) by
      rw [← Real.rpow_add hp,add_halves]]
    ring
  have h0 : 0 ≤ overhead q := by unfold overhead; positivity
  by_cases hn' : P ≤ q
  · have hpn := hN q ((le_max_left _ _).trans hn')
    have hplus := hpn _ _ H K ⟨hq,hf,hh,hk,hm,hn,hv'⟩
    have hminus := hpn c (-d) H K ⟨hq,hf.neg,hh,hk,hm,by rwa [addOrderOf_neg],hv'⟩
    have hvol := strict_product _ hq (hM q ((le_max_right _ _).trans hn')) hv
    refine (conflict hf hplus hminus hvol).mono (le_trans ?_ big)
    rw [Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF)) h0
  have hsmall : vol₂ H K ≤ F :=
    hv'.trans ((Real.rpow_le_self_of_one_le hq' (by linarith)).trans
      ((Nat.cast_le.mpr (le_of_not_ge hn')).trans (le_max_right _ _)))
  refine BoxBound.mono (A := overhead q * F^2) ?_
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hε) h0).trans big)
  intro x y s hs t ht w v
  exact profiles_to_tile hf hs ht (fun _ hx => (mem_units.mp (hs hx)).2)
    (fun _ hy => (mem_units.mp (ht hy)).2)
    (trivial_profile hF hsmall) (trivial_profile hF hsmall) w v

end BoxMoments.Separate
