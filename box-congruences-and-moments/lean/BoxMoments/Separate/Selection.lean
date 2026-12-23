module

public import BoxMoments.Separate.Short
public import BoxMoments.Pairing.Selection

/-!
# Choice of a divisor above the volume squared

At a new modulus the tied primes may change. The fourth-power bound
controls their entire loss, without comparing the two sets of ties.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Patch

variable {q M : ℕ} [NeZero q] {ε : ℝ}

theorem fits (c d : ZMod q) (hm : M^2 ≤ q) : M * extra c d ≤ q := by
  have h : extra c d ^ 2 ≤ q :=
    (Nat.pow_le_pow_right (extra_pos _ _) (show 2 ≤ 4 by decide)).trans (fourth c d)
  nlinarith [sq_nonneg ((M:ℤ)-extra c d)]

theorem short_boxes (hb : IntegralSupply 2) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1))
    (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (c d : ZMod q) (H K : ℕ), Full c d → 0 < H → 0 < K →
      H ≤ addOrderOf c → K ≤ addOrderOf d → H*K*extra c d ≤ q →
      BoxBound c d H K (A * vol₂ H K ^ ε) := by
  obtain ⟨A,hA,ha⟩ := polynomial hb he
  obtain ⟨B,_,hb'⟩ := prime_boxes hp he
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro q inst c d H K hf hh hk hm hn hv
  have hpos := Real.one_le_rpow (vol_ge_one hh hk) he.le
  have ho := one_le_mul_of_one_le_of_one_le (hA.trans (le_max_left A B)) hpos
  by_cases hg : H ≤ depth d
  · exact (wide_gcd hf hg hn).mono ho
  by_cases hg' : K ≤ depth c
  · exact (wide_gcd hf.symm hg' hm).swap.mono ho
  have h2 : 2 ≤ H*K :=
    (show 2 ≤ H by have := depth_pos d; omega).trans (Nat.le_mul_of_pos_right _ hk)
  have hq : 1 < q := h2.trans ((Nat.le_mul_of_pos_right _ (extra_pos c d)).trans hv)
  have hu := mul_le_mul_of_nonneg_right (le_max_left A B) (zero_le_one.trans hpos)
  rcases le_total q ((H*K)^2) with hs | hs
  · exact (ha q hq c d _ _ hf hh hk hm hn hv
      (hs.trans (Nat.pow_le_pow_right (by omega) (by decide)))).mono hu
  have hM : H*K ≤ (H*K)^2 := Nat.le_self_pow (by decide) _
  obtain ⟨r,hr,hrl,hc⟩ := divisor_near (h2.trans hM) hs
  have hl := hM.trans hrl
  have hr' : 1 < r := h2.trans hl
  let : NeZero r := ⟨by omega⟩
  have hf' := hf.reduce hr
  have hm' := order_red hr (le_of_not_ge hg') hl
  have hn' := order_red hr (le_of_not_ge hg) (show K*H ≤ r by rwa [Nat.mul_comm])
  apply BoxBound.project hr
  rcases hc with hp' | hm''
  · have hw : Within H K (addOrderOf (red r c)) (addOrderOf (red r d)) :=
      ⟨hh,hk,hm',hn',by rw [show Nat.lcm _ _ = r from hf']; exact hl⟩
    exact (hb' r hp' _ _ _ _ hw).mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans hpos))
  · rw [← pow_mul] at hm''
    exact (ha r hr' _ _ _ _ hf' hh hk hm' hn' (fits _ _ hrl) hm'').mono hu

end BoxMoments.Separate
