module

public import BoxMoments.Widths.Repeat

/-!
# The fourth power of one list against the second power of another
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {A B K ε : ℝ} {q : ℕ}

theorem factor_cost (a b : Input q) (k l : ℕ) :
    cost a b k l ε (B*A) = B * cost a b k l ε A := by
  simp only [cost,scaleTerm,mul_assoc]

theorem split_cost (a b : Input q) (k : ℕ) :
    loss q k * cost a b k 2 ε A = coverFactor q k 2 *
      cost a b k 2 ε (count (Fin (k+2)) q * A) := by
  rw [loss,factor_cost,mul_assoc]

theorem local_three (he : 0 ≤ ε) (h : Leading.Tiled (fun _ : Fin 3 => 1) 2 ε K)
    (hB : 3 ≤ B) (hb : TwoAt ε B) : LocalEstimate 1 ε (max K (B^2)) := by
  intro q inst hq a b
  rw [split_cost]
  have hnn : 0 ≤ count (Fin (1+2)) q * max K (B^2) :=
    mul_nonneg (sq_nonneg _) ((sq_nonneg B).trans (le_max_right _ _))
  refine covered (z := a.phase) (fun x hx => anchor (a.phase_unit x hx))
    Nat.one_pos (by decide) hnn ?_
  intro d s t hs ht ha _ hbt
  rw [factor_cost,← three_power,← three_cost]
  exact full_bound h hq _ (full_three (a := a.cut s hs) (b := b.cut t ht) ha hbt)
    (small_proper (by simp) he hB hb _)

def Ranges (n : ℕ) := Leading.StrictRanges (fun _ : Fin n => 1)

theorem repeat_one (he : 0 < ε) (h : Ranges 3) (hp : Pairing.TwoLists) :
    ∃ A, 1 ≤ A ∧ RepeatAt 1 ε A := by
  obtain ⟨K,hK⟩ := Leading.tiled_endpoint (fun _ : Fin 3 => Nat.one_pos) h
    (by norm_num : (1:ℝ) ≤ 2) (half_pos he)
  obtain ⟨B,hB,hb⟩ := two_at (half_pos he) hp
  exact repeat_of_local he ((show 1 ≤ B^2 by nlinarith).trans (le_max_right _ _))
    (local_three (half_pos he).le hK hB hb) (fun _ _ _ _ => three_reduce)

end BoxMoments.Widths
