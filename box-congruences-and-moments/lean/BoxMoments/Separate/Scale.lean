module

public import BoxMoments.Separate.Strict

/-!
# Loss on the volume term only

Shrink a tile in the usual conductor allocation until it fits the
smaller volume budget. The two singleton constraints stay unchanged.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Separate

open Pairing Pairing.Local

variable {q H K m n : ℕ} [NeZero q] {c d : ZMod q}

theorem fourth_penalty (a i j : ℕ) : penalty a i j * 4 ≤ a := by
  unfold penalty
  split
  · have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hκ : κ ≤ 1/4 := by unfold κ; nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have hp : 0 ≤ κ := by unfold κ; nlinarith
    have h := (Nat.floor_le (mul_nonneg hp (Nat.cast_nonneg a))).trans
      (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg a))
    have h' : (loss a:ℝ)*4 ≤ a := by unfold loss; linarith
    exact_mod_cast h'
  simp

theorem fourth (c d : ZMod q) : extra c d ^ 4 ≤ q := by
  unfold extra
  rw [← prod_pow]
  refine le_trans ?_ (show (∏ p ∈ q.primeFactors, p ^ ord p q) = q from
    Nat.prod_factorization_pow_eq_self (NeZero.ne q)).le
  refine prod_le_prod ?_
  intro p hp
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (fourth_penalty ..)

def scale' (H K : ℕ) (c d : ZMod q) :=
  max (max 1 ((H:ℝ)/addOrderOf c))
    (max ((K:ℝ)/addOrderOf d) (vol₂ H K * extra c d / q))

omit [NeZero q] in
theorem sharp {c d : ZMod q} (hf : Full c d) (hL : extra c d = 1) :
    scale' H K c d = scale₂ H K (addOrderOf c) (addOrderOf d) := by
  rw [scale',scale₂,show Nat.lcm (addOrderOf c) (addOrderOf d) = q from hf,hL,
    Nat.cast_one,mul_one,vol₂]

omit [NeZero q] in
theorem regular_le (hf : Full c d) :
    scale₂ H K (addOrderOf c) (addOrderOf d) ≤ scale' H K c d := by
  unfold scale₂ scale'
  rw [show Nat.lcm (addOrderOf c) (addOrderOf d) = q from hf]
  exact max_le_max le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (extra_pos c d)))
    (Nat.cast_nonneg _)))

theorem shrink {L R B : ℝ} (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 1 ≤ B) (hv : B ≤ L*R) :
    ∃ l r, 1 ≤ l ∧ 1 ≤ r ∧ l ≤ L ∧ r ≤ R ∧ l*r = B := by
  have hh := le_min hl hb
  have hp := zero_lt_one.trans_le hh
  refine ⟨_,B / min L B,hh,(one_le_div hp).mpr (min_le_right _ _),min_le_left _ _,
    (div_le_iff₀ hp).mpr ?_,mul_div_cancel₀ _ hp.ne'⟩
  rcases le_total L B with h | h
  · rwa [min_eq_left h,mul_comm]
  rw [min_eq_right h]
  exact le_mul_of_one_le_left (zero_le_one.trans hb) hr

theorem allocate (hf : Full c d) (hh : 0 < H) (hk : 0 < K) :
    ∃ L R : ℝ, 1 ≤ L ∧ 1 ≤ R ∧ L ≤ H ∧ R ≤ K ∧ L ≤ addOrderOf c ∧ R ≤ addOrderOf d ∧
      L*R*extra c d ≤ q ∧ (H:ℝ)/L * ((K:ℝ)/R) ≤ scale' H K c d := by
  obtain ⟨L,R,hl,hr,hL,hR,hm,hn,_,hc⟩ :=
    allocate_two hh hk (addOrderOf_pos c) (addOrderOf_pos d)
  have hloss : 0 < (extra c d:ℝ) := Nat.cast_pos.mpr (extra_pos _ _)
  have hb : 1 ≤ (q:ℝ) / extra c d :=
    (one_le_div hloss).mpr (Nat.cast_le.mpr
      ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (fourth c d)))
  rcases le_total (L*R) ((q:ℝ) / extra c d) with hv | hv
  · exact ⟨L,R,hl,hr,hL,hR,hm,hn,(le_div_iff₀ hloss).mp hv,hc.le.trans (regular_le hf)⟩
  obtain ⟨l,r,h₁,h₂,h₃,h₄,he⟩ := shrink hl hr hb hv
  refine ⟨l,r,h₁,h₂,h₃.trans hL,h₄.trans hR,h₃.trans hm,h₄.trans hn,
    (le_div_iff₀ hloss).mp he.le,?_⟩
  rw [div_mul_div_comm,he,div_div_eq_mul_div]
  exact (le_max_right _ _).trans (le_max_right _ _)

end BoxMoments.Separate
