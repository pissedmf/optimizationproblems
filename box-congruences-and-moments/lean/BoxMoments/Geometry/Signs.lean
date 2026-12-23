module

public import BoxMoments.Geometry.Diagonal

/-!
# Strict partial orders give all negative height signs at the same point
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Geometry

open Modulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r p q b : ℕ} {σ A B C₀ γ : ℝ}
variable {d : ι → ℕ} {x : Fin r → ι → ℤ} {c : Grid.rect d → ℤ}
variable {pairs : Datum → Prop} {H : Heights pairs (Option (Blocks ι r))}
variable {y : H.Y.Point} {L : ι → ℕ} {v : Grid.rect d → ZMod q}

theorem Pullback.rest (D : Pullback d H y (boxSize L) p x c C₀ A B)
    (hq : 0 < q) (hL : ∀ i, 0 < L i) (hx : ∀ j, x j ∈ sites 0 L)
    (hg : ∀ j, Leading.Strong d (extend d v) L γ (x j))
    (hc : ∀ k, (c k : ZMod q) = v k)
    (hz : ∀ j J, ¬p ∣ ((partials d).eval J (x j) c).natAbs)
    (j : Blocks ι r) :
    H.height y (some j) ≤ -γ * Real.log (boxSize L) + 2*B := by
  have hu (i) (J) : (partials d).eval J (x i) c ≠ 0 := by
    intro h
    exact hz i J (by rw [h,Int.natAbs_zero]; exact dvd_zero _)
  have he : q ∣ content d x c := dvd_content fun i => by
    rw [partials_cast _ _ _ hc]
    exact (hg i).1
  have ha := order_le_gain (content_pos j.1 (hu j.1 ∅)) hq he (hu j.1 j.2.val)
  rw [partials_cast _ _ _ hc] at ha
  have hp : 0 < volume L := zero_lt_one.trans_le (volume_ge_one hL)
  have hb := zero_lt_one.trans_le (budget_ge_one (sides_ge_one hL) d j.2.val)
  have hl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp γ) hb)
    ((hg j.1).2 j.2.val j.2.property)
  rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' hb.ne',Real.log_rpow hp] at hl
  rw [boxSize_cast]
  linarith only [ha,hl,D.others j,D.localHeight j,height_budget d hL (hx j.1) j.2.val]

theorem Pullback.negative (D : Pullback d H y (boxSize L) p x c C₀ A B)
    (hr : 3 ≤ r) (hB : 0 ≤ B) (hq : 0 < q) (hL : ∀ i, 0 < L i)
    (hp : (boxSize L : ℝ)^σ < p) (hk : Fintype.card (Grid.rect d) ≤ boxSize L)
    (hx : ∀ j, x j ∈ sites 0 L) (hsize : ∀ k, (c k).natAbs ≤ boxSize L^b)
    (hg : ∀ j, Leading.Strong d (extend d v) L γ (x j))
    (hc : ∀ k, (c k : ZMod q) = v k)
    (hz : ∀ j J, ¬p ∣ ((partials d).eval J (x j) c).natAbs)
    (hgap : charge d b C₀ + γ ≤ ((r : ℝ)-2)*σ) :
    Negative H y A γ (Real.log (boxSize L)) (((r:ℝ)+3)*B) := by
  have hh : 2*B ≤ ((r:ℝ)+3)*B := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) hB
  have he : B ≤ ((r:ℝ)+3)*B := by linarith
  exact ⟨D.diag.ample.trans (add_le_add_right he _),D.diag.count.trans he,
    D.first hr hL hp hk hx hsize hgap,fun j => (D.rest hq hL hx hg hc hz j).trans
      (add_le_add_right hh _)⟩

end BoxMoments.Geometry
