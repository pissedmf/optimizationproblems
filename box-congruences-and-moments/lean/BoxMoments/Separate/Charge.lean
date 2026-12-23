module

public import BoxMoments.Separate.Sites

/-!
# Local costs for both coordinates of a witness

The first two indices after the modulus exponent are the coefficient
depths. Interchanging them gives the cost of the second coordinate.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Separate

open Pairing Pairing.Local

def charge (a i j s : ℕ) (x : ℝ) : ℕ :=
  if i+j = 0 then cost a s x else j + ⌈((a:ℝ)-(i+j))*x⌉₊

def penalty (a i j : ℕ) := if i+j = 0 then loss a else 0

variable {a i j s t f g : ℕ} {x y : ℝ}

theorem combine (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hij : i+j ≤ a)
    (hf : charge a i j s y ≤ f) (hg : charge a j i t (1-x) ≤ g) :
    a ≤ f+g+penalty a i j+min s t := by
  unfold charge at hf hg
  unfold penalty
  rw [add_comm j i,add_comm (j:ℝ)] at hg
  split_ifs at hf hg ⊢
  · exact mixed hx hxy hy hf hg
  have h₁ := Nat.le_ceil (((a:ℝ)-(i+j))*y)
  have h₂ := Nat.le_ceil (((a:ℝ)-(i+j))*(1-x))
  have ha : 0 ≤ (a:ℝ)-(i+j) := sub_nonneg.mpr (by exact_mod_cast hij)
  have hr : (a:ℝ) ≤ f+g := by
    have hu : (j:ℝ)+⌈((a:ℝ)-(i+j))*y⌉₊ ≤ f := by exact_mod_cast hf
    have hv : (i:ℝ)+⌈((a:ℝ)-(i+j))*(1-x)⌉₊ ≤ g := by exact_mod_cast hg
    linarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
  have : a ≤ f+g := by exact_mod_cast hr
  omega

theorem charge_le {p : ℕ} [Fact p.Prime] {A B T : ℤ} {P Q : Polynomial ℤ}
    (ha : 0 < a) (hi : Capped p a i A) (hj : Capped p a j B)
    (ht : Capped p a s T) (hs : i+j ≠ 0 → s = 0)
    (hij : i+j ≤ a) (h : Clears p a A B T P Q) (hp : 0 < (centred P).natDegree)
    (hf : Exact p f (centred P).leadingCoeff) (hl : s ≤ f) :
    charge a i j s (share (centred P).natDegree (centred Q).natDegree) ≤ f := by
  unfold charge
  split
  · exact h.tied (hi.exact_zero ha (by omega)) (hj.exact_zero ha (by omega)) ht hp hf hl
  next hn => exact h.untied hi hj (ht.exact_zero ha (hs hn)) hij hp hf

end BoxMoments.Separate
