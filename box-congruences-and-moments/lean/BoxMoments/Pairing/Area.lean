module

public import BoxMoments.Pairing.Precision

/-!
# Area of the reduced rectangle and uniform gain of input digits
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

variable {q a b X Y C H K A N Z : ℕ} {γ : ℝ}

theorem budget (hq : 0 < q) (hb : (↑(2*C*A^2 : ℕ) : ℝ) ≤ (q : ℝ)^(γ/2))
    (hv : vol₂ H K ≤ (q : ℝ)^(1-γ)) (hl : q ≤ 2*C*N*(X*Y))
    (hz : Z * (X*Y) ≤ A^2*(H*K)) :
    Z * (q : ℝ)^(γ/2) ≤ (N : ℝ) := by
  have hqp : 0 < (q : ℝ) := by positivity
  have ht : Z*q ≤ 2*C*A^2 * N * (H*K) := by
    calc
      _ ≤ Z*(2*C*N*(X*Y)) := Nat.mul_le_mul_left _ hl
      _ = 2*C*N * (Z * (X*Y)) := by ring
      _ ≤ 2*C*N * (A^2*(H*K)) := Nat.mul_le_mul_left _ hz
      _ = _ := by ring
  have hu : (Z : ℝ)*q ≤ (↑(2*C*A^2 : ℕ) : ℝ) * N * vol₂ H K := by
    unfold vol₂; exact_mod_cast ht
  apply le_of_mul_le_mul_right _ hqp
  rw [mul_right_comm (Z : ℝ)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)) hv
    (show 0 ≤ vol₂ H K by unfold vol₂; positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  calc
    _ = N * ((q : ℝ)^(γ/2) * (q : ℝ)^(1-γ) * (q : ℝ)^(γ/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hqp,← Real.rpow_add hqp,
      show γ/2+(1-γ)+γ/2 = 1 by ring,Real.rpow_one]

theorem widths (X Y H K A : ℕ) :
    (A*H/X)*(A*K/Y) * (X*Y) ≤ A^2*(H*K) := by
  rw [mul_mul_mul_comm]
  exact (Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)).trans_eq (by ring)

theorem growth (hq : 0 < q) (hc : 0 < C) (hx : 0 < X) (hy : 0 < Y)
    (hX : X ≤ A*H) (hY : Y ≤ A*K)
    (hb : (↑(2*C*A^2 : ℕ) : ℝ) ≤ (q : ℝ)^(γ/2)) (hv : vol₂ H K ≤ (q : ℝ)^(1-γ)) :
    (q : ℝ)^(γ/2) ≤ gain q X Y C := by
  have hl : q ≤ 2*C*gain q X Y C*(X*Y) := by
    refine (gain_lower hx hy hc).trans ?_
    calc
      _ ≤ 2*(X*Y*C*gain q X Y C) := by omega
      _ = _ := by ring
  have hz : 1*(X*Y) ≤ A^2*(H*K) := by
    rw [one_mul]
    exact (Nat.mul_le_mul hX hY).trans_eq (by ring)
  simpa only [Nat.cast_one,one_mul] using budget hq hb hv hl hz

theorem reduced_size (hq : 0 < q) (ha : 0 < a) (hc : 0 < C) (hx : 0 < X) (hy : 0 < Y)
    (hX : X ≤ A*H) (hY : Y ≤ A*K) (hg : 0 < γ)
    (hb : (↑(2*C*A^2 : ℕ) : ℝ) ≤ (q : ℝ)^(γ/2)) (hv : vol₂ H K ≤ (q : ℝ)^(1-γ))
    (ht : q ∣ a * (X*Y)) (ho : a ≤ b) (hd : Nat.gcd a b ∣ 2) (hq' : b ∣ q) :
    (q : ℝ)^(γ/2) ≤ precision q a b X Y C ∧
    (↑(A*H/X : ℕ) : ℝ) * ↑(A*K/Y : ℕ) ≤ (precision q a b X Y C : ℝ)^(1-γ/2) := by
  let N := precision q a b X Y C
  have hl := precision_lower hq ha hx hy hc ht ho hd
  have hr := budget hq hb hv hl (widths X Y H K A)
  have hm : (1 : ℝ) ≤ ↑(A*H/X * (A*K/Y) : ℕ) := Nat.one_le_cast.mpr
    (Nat.mul_pos (Nat.div_pos hX hx) (Nat.div_pos hY hy))
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (precision_pos (ha.trans_le ho))
  refine ⟨(le_mul_of_one_le_left (by positivity) hm).trans hr,?_⟩
  rw [← Nat.cast_mul,Real.rpow_sub hn,Real.rpow_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le
    (Nat.cast_le.mpr (precision_le hq' hq)) (by positivity)) (Nat.cast_nonneg _)).trans hr

end BoxMoments.Pairing
