module

public import BoxMoments.PathGeometry.First

/-!
# The remaining heights at the same point
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.PathGeometry

open Geometry Cluster Systems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Finset (ι → ℕ)}
  {K r p q : ℕ} {σ A B C₀ γ ρ : ℝ} {pairs : Datum → Prop}
  {x : Fin r → ι → ℤ} {c : Entries Λ → ℤ} {L : ι → ℕ}

theorem single_budget (i : ι) :
    budget (Pi.single i 1) (sides L) univ = sides L i := by
  rw [budget,prod_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ h
  simp [Pi.single_eq_of_ne h]

theorem fits_log (hΛ : Path.Window Λ) (hL : ∀ i, 0 < L i)
    (hf : Path.Fits Λ (sides L) ((q:ℝ)^(1-γ))) (hg : 0 < γ) (hq : 1 < q) :
    Real.log (boxSize L) ≤ Fintype.card ι * Real.log q := by
  have hp : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hi (i) : sides L i ≤ (q : ℝ) := by
    rw [← single_budget i]
    exact (hf _ (hΛ.axes i)).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
        (by linarith : 1-γ ≤ 1))
  rw [boxSize_cast,volume,vol,Real.log_prod (fun i _ =>
    (zero_lt_one.trans_le (sides_ge_one hL i)).ne')]
  have hh := sum_le_sum (s := univ) fun i _ =>
    Real.log_le_log (zero_lt_one.trans_le (sides_ge_one hL i)) (hi i)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hh

def gap (ι : Type*) [Fintype ι] (γ : ℝ) := γ/(2*Fintype.card ι)

theorem Congruence.rest {H : Heights pairs (Option (Labels Λ r))} {y : H.Y.Point}
    (D : Congruence K ρ H y (boxSize L) p x c C₀ A B) (hΛ : Path.Window Λ)
    (hB : 0 ≤ B) (hL : ∀ i, 0 < L i) (hf : Path.Fits Λ (sides L) ((q:ℝ)^(1-γ)))
    (hg : 0 < γ) (hq : 1 < q) (hr : 0 < ρ) (hr' : ρ < 1) (hrg : ρ < γ/2)
    (hx : ∀ j, x j ∈ sites 0 L)
    (hc : ∀ i j, evaluate Λ c j (fun a => (x i a : ZMod q)) = 0)
    (hu : ∀ i, Rigid Λ q K c (x i)) (hz : ∀ i j, evaluate Λ c j (x i) ≠ 0)
    [Nonempty ι] (j : Labels Λ r) :
    H.height y (some j) ≤ -gap ι γ * Real.log (boxSize L) + 2*B := by
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw := Real.log_le_log (zero_lt_one.trans_le
    (budget_ge_one (sides_ge_one hL) j.2.val univ)) (hf _ j.2.property)
  rw [Real.log_rpow hp] at hw
  have hd := (local_bound (common_pos j.1 j.2 (hz _ _)) (by omega) hc hu).trans D.precision
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := mul_le_mul_of_nonneg_left (fits_log hΛ hL hf hg hq)
    (show 0 ≤ gap ι γ by unfold gap; positivity)
  rw [← mul_assoc,show gap ι γ * (Fintype.card ι : ℝ) = γ/2 by unfold gap; field_simp] at he
  have hl := Real.log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  linarith only [D.others j,he,hw,height_budget j.2.val hL (hx j.1) univ,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr'.le),
    mul_nonneg hr.le hB,mul_nonneg (sub_nonneg.mpr hrg.le) hl.le]

end BoxMoments.PathGeometry
