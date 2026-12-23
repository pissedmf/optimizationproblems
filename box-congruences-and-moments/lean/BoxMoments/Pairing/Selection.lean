module

public import BoxMoments.Pairing.Injective
public import BoxMoments.Moments.PrimePower

/-!
# Selecting a prime or a polynomially bounded divisor

We use Theorem 7.2 in the prime case. This allows the cutoff (HK)²,
without a determinant estimate for large prime factors.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {q H K m n : ℕ} [NeZero q] {c d : ZMod q} {ε : ℝ}

theorem Within.scale_eq (hw : Within H K m n) : scale₂ H K m n = 1 := by
  obtain ⟨hh,hk,hm,hn,hv⟩ := hw
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hh.trans_le hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hn
  have hv' : 0 < (Nat.lcm m n : ℝ) := by exact_mod_cast (Nat.mul_pos hh hk).trans_le hv
  apply le_antisymm
  · exact max_le (max_le le_rfl ((div_le_one hm').mpr (by exact_mod_cast hm)))
      (max_le ((div_le_one hn').mpr (by exact_mod_cast hn))
        ((div_le_one hv').mpr (by exact_mod_cast hv)))
  · exact (le_max_left _ _).trans (le_max_left _ _)

theorem prime_boxes (h : Leading.StrictRanges (fun _ : Fin 2 => 1)) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
    ∀ (c d : ZMod p) (H K : ℕ), Within H K (addOrderOf c) (addOrderOf d) →
    BoxBound c d H K (C * vol₂ H K ^ ε) := by
  obtain ⟨C,hC,hc⟩ := reciprocal_prime_power h he
  refine ⟨C,hC,?_⟩
  intro p inst hp c d H K hw a b s hs t ht w v
  have hl : ∀ i, 0 < ![H,K] i := by simp [Fin.forall_fin_two,hw.1,hw.2.1]
  have hst : ∀ i, ![s,t] i ⊆ units p (![a,b] i) (![H,K] i) := by
    simpa only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one] using And.intro hs ht
  have hb := hc p 1 p hp (pow_one _).symm hp.one_lt ![c,d] ![a,b] ![H,K] ![s,t] ![w,v] hl hst
  have ho : (fun i => addOrderOf (![c,d] i)) = ![addOrderOf c,addOrderOf d] := by
    funext i; fin_cases i <;> rfl
  rw [Sharp,ho,two_scale,hw.scale_eq,mul_one,finite_two,finite_mass] at hb
  simpa [volume,vol,sides,Fin.prod_univ_two,vol₂] using hb

def JointBoxes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (c d : ZMod q) (H K : ℕ), Full c d → Within H K (addOrderOf c) (addOrderOf d) →
    BoxBound c d H K (A * vol₂ H K ^ ε)

theorem joint_boxes (hs : SmallModuli) (hp : Leading.StrictRanges (fun _ : Fin 2 => 1)) :
    JointBoxes := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := hs ε he
  obtain ⟨B,_,hb⟩ := prime_boxes hp he
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro q inst c d H K hf hw
  obtain ⟨hh,hk,hm,hn,hbq⟩ := hw
  have hv := Real.one_le_rpow (vol_ge_one hh hk) he.le
  have ho := one_le_mul_of_one_le_of_one_le (hA.trans (le_max_left A B)) hv
  by_cases hg : H ≤ depth d
  · exact (wide_gcd hf hg hn).mono ho
  by_cases hg' : K ≤ depth c
  · exact (wide_gcd hf.symm hg' hm).swap.mono ho
  have h2 : 2 ≤ H*K :=
    (show 2 ≤ H by have := depth_pos d; omega).trans (Nat.le_mul_of_pos_right _ hk)
  rw [show Nat.lcm (addOrderOf c) (addOrderOf d) = q from hf] at hbq
  obtain ⟨r,hr,hl,hc⟩ := divisor_near h2 hbq
  have hr' : 1 < r := h2.trans hl
  let : NeZero r := ⟨by omega⟩
  have hf' := hf.reduce hr
  have hw' : Within H K (addOrderOf (red r c)) (addOrderOf (red r d)) :=
    ⟨hh,hk,order_red hr (le_of_not_ge hg') hl, order_red hr (le_of_not_ge hg)
      (by rwa [Nat.mul_comm]), by rw [show Nat.lcm _ _ = r from hf']; exact hl⟩
  apply BoxBound.project hr
  rcases hc with hp' | hu
  · exact (hb r hp' _ _ _ _ hw').mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans hv))
  · exact (ha r hr' _ _ _ _ hf' hw' hu).mono (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans hv))

end BoxMoments.Pairing
