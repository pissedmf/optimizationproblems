module

public import BoxMoments.Geometry.Model

/-!
# Choosing the number of sites and bounding the first height
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace BoxMoments.Geometry

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {r p M b : ℕ} {σ A B C₀ : ℝ}

theorem copies (hs : 0 < σ) (C : ℝ) : ∃ r : ℕ, 3 ≤ r ∧ C ≤ ((r : ℝ) - 2) * σ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 3 (C/σ + 2))
  obtain ⟨h,h'⟩ := max_lt_iff.mp hr
  exact ⟨r,by exact_mod_cast h.le,((div_lt_iff₀ hs).mp (by linarith : C/σ < r - 2)).le⟩

theorem parameters {c : κ → ℤ} (hm : 0 < M) (hc : ∀ j, (c j).natAbs ≤ M^b) :
    ∑ j, hInt (c j) ≤ Fintype.card κ * (b : ℝ) * Real.log M := by
  have hh := sum_le_sum (s := univ) fun j _ => hInt_bound hm (hc j)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using hh

theorem Diagonal.bound {Y : Datum} {y : Y.Point} {c : κ → ℤ}
    (D : Diagonal Y y r M p C₀ A B (∑ j, hInt (c j))) (hr : 3 ≤ r)
    (hm : 0 < M) (hp : (M : ℝ)^σ < p) (hc : ∀ j, (c j).natAbs ≤ M^b) :
    D.canonical + 2 * D.base ≤ Y.canonical y +
      (2 * (C₀ + Fintype.card κ * (b : ℝ)) - ((r : ℝ)-2)*σ) * Real.log M + (r+1:ℝ)*B := by
  have hl := Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) σ) hp.le
  rw [Real.log_rpow (Nat.cast_pos.mpr hm)] at hl
  have hn : 0 ≤ (r : ℝ) - 2 := by have : (3 : ℝ) ≤ r := by exact_mod_cast hr
                                  linarith
  have hd := mul_le_mul_of_nonneg_left (hl.trans D.localHeight) hn
  linarith only [hd,D.blowup,D.parameters,Geometry.parameters hm hc]

def charge (d : ι → ℕ) (b : ℕ) (C₀ : ℝ) :=
  2 * (C₀ + Fintype.card (Grid.rect d) * (b : ℝ)) + ((1 + (∑ i, d i) + b : ℕ) : ℝ)

variable {d : ι → ℕ} {x : Fin r → ι → ℤ} {c : Grid.rect d → ℤ}
variable {pairs : Datum → Prop} {H : Heights pairs (Option (Blocks ι r))}
variable {y : H.Y.Point} {L : ι → ℕ} {γ : ℝ}

theorem Pullback.first (D : Pullback d H y (boxSize L) p x c C₀ A B)
    (hr : 3 ≤ r) (hL : ∀ i, 0 < L i) (hp : (boxSize L : ℝ)^σ < p)
    (hk : Fintype.card (Grid.rect d) ≤ boxSize L)
    (hx : ∀ j, x j ∈ sites 0 L) (hc : ∀ j, (c j).natAbs ≤ boxSize L^b)
    (hgap : charge d b C₀ + γ ≤ ((r : ℝ)-2)*σ) :
    H.height y none ≤ H.Y.canonical y - γ * Real.log (boxSize L) + ((r:ℝ)+3)*B := by
  let j : Fin r := ⟨0,by omega⟩
  have hm := boxSize_pos hL
  have he := hInt_bound hm (partials_size d hL ∅ (hx j) hc hk)
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have hh := mul_le_mul_of_nonneg_right hgap hl
  unfold charge at hh
  linarith only [hh,he,D.evaluation j,D.main,D.diag.bound hr hm hp hc]

end BoxMoments.Geometry
