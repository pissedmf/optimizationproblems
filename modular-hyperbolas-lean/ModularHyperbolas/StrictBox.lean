module

public import ModularHyperbolas.Estimates

/-!
# Admissible boxes in the strict range

Elementary size relations for one site set satisfying the local conditions.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ} {d : Fin n → ℕ} {γ : ℝ}

/-- One instance of the counting problem in the strict range. -/
structure StrictBox (d : Fin n → ℕ) (γ : ℝ) where
  q : ℕ
  hq : 2 ≤ q
  a : Fin n → ℤ
  H : Fin n → ℕ
  hH : ∀ i, 0 < H i
  F : ℕ → MvPolynomial (Fin n) ℤ
  S : Finset (Fin n → ℤ)
  inside : (↑S : Set _) ⊆ box a H
  local_at : ∀ x ∈ S, LocalConditions q d F x
  cap : (weightedVolume d H : ℝ) ≤ (q : ℝ) ^ (1 - γ)

namespace StrictBox

variable (X : StrictBox d γ)

/-- Ordinary volume. -/
def M : ℕ := volume X.H

/-- Weighted volume. -/
def U : ℕ := weightedVolume d X.H

theorem card_le : X.S.card ≤ X.M := by
  have hs : X.S ⊆ sites X.a X.H := fun _ hx => mem_sites.mpr (X.inside hx)
  simpa [M] using Finset.card_le_card hs

theorem one_le_M : 1 ≤ X.M :=
  show 0 < ∏ i, X.H i from Finset.prod_pos fun i _ => X.hH i

theorem M_le_U (hd : ∀ i, 0 < d i) : X.M ≤ X.U := by
  unfold M U weightedVolume volume
  refine Finset.prod_le_prod fun i _ => ?_
  simpa using Nat.pow_le_pow_right (X.hH i) (show 1 ≤ d i from hd i)

theorem M_le_q (hd : ∀ i, 0 < d i) (hg : 0 < γ) : X.M ≤ X.q := by
  have hq : (1 : ℝ) ≤ X.q := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) X.hq)
  apply (X.M_le_U hd).trans
  exact Nat.cast_le.mp (X.cap.trans (Real.rpow_le_self_of_one_le hq (by linarith)))

end StrictBox

end ModularHyperbolas
