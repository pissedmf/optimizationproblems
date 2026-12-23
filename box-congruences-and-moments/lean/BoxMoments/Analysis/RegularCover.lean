module

public import BoxMoments.Analysis.Powers

/-!
# Averaging an even power over a cover of constant multiplicity

The cost depends on the ratio between the number of sets and the
multiplicity. The remaining factor in the frequency sum can be any
fixed nonnegative function.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments

variable {α β : Type*} [DecidableEq α] {q k R : ℕ} [NeZero q]
  {s : Finset α} {t : Finset β} {S : β → Finset α} {B L : ℝ}

structure RegularCover (s : Finset α) (t : Finset β) (S : β → Finset α) (R : ℕ) : Prop where
  sub : ∀ b ∈ t, S b ⊆ s
  card : ∀ x ∈ s, (t.filter fun b => x ∈ S b).card = R

def weightedMoment (k : ℕ) (f : ZMod q → ℂ) (g : ZMod q → ℝ) :=
  (∑ u, ‖f u‖^(2*k) * g u) / (q : ℝ)

theorem RegularCover.wave_sum (h : RegularCover s t S R)
    (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) :
    ∑ b ∈ t, wave (S b) z w u = (R:ℂ) * wave s z w u := by
  have he (b : β) (hb : b ∈ t) : S b = s.filter (· ∈ S b) := by
    ext x
    rw [mem_filter]
    exact ⟨fun hx => ⟨h.sub b hb hx,hx⟩,And.right⟩
  calc
    _ = ∑ b ∈ t, ∑ x ∈ s, if x ∈ S b then w x * ZMod.stdAddChar (z x * u) else 0 := by
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter,← he b hb]
      rfl
    _ = _ := by
      rw [sum_comm,wave,mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,sum_const,h.card x hx,nsmul_eq_mul]

theorem RegularCover.pointwise (h : RegularCover s t S R) (hk : 0 < k)
    (z : α → ZMod q) (w : α → ℂ) (u : ZMod q) :
    (R:ℝ)^(2*k) * ‖wave s z w u‖^(2*k) ≤
      (t.card:ℝ)^(2*k-1) * ∑ b ∈ t, ‖wave (S b) z w u‖^(2*k) := by
  have he := norm_sum_le t (fun b => wave (S b) z w u)
  rw [h.wave_sum,norm_mul,Complex.norm_natCast] at he
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  have hh := pow_sum_le_card_mul_sum_pow (s := t) (f := fun b => ‖wave (S b) z w u‖)
    (fun _ _ => norm_nonneg _) (2*k-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at hh

theorem RegularCover.bound (h : RegularCover s t S R) (hk : 0 < k)
    (hR : 0 < R) (hL : (t.card:ℝ) ≤ L * R) (hB : 0 ≤ B)
    (z : α → ZMod q) (w : α → ℂ) (g : ZMod q → ℝ) (hg : ∀ u, 0 ≤ g u)
    (hc : ∀ b ∈ t, weightedMoment k (wave (S b) z w) g ≤ B) :
    weightedMoment k (wave s z w) g ≤ L^(2*k) * B := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  apply le_of_mul_le_mul_left _ (pow_pos hr (2*k))
  calc
    _ ≤ (t.card:ℝ)^(2*k-1) * ∑ b ∈ t, weightedMoment k (wave (S b) z w) g := by
      unfold weightedMoment
      rw [← sum_div,← mul_div_assoc,← mul_div_assoc,sum_comm (s := t),mul_sum,mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
      rw [← sum_mul,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.pointwise hk z w u) (hg _)
    _ ≤ (t.card:ℝ)^(2*k-1) * ((t.card:ℝ)*B) :=
      mul_le_mul_of_nonneg_left (by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hc)
        (by positivity)
    _ = (t.card:ℝ)^(2*k)*B := by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
    _ ≤ (L*R)^(2*k)*B := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _) hB
    _ = _ := by rw [mul_pow,mul_comm (L^_),mul_assoc]

end BoxMoments
