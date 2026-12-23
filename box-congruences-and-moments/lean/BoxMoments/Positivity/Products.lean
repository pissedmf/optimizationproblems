module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-!
# Two estimates for mixed intersections

The degree of a list is the symmetric intersection product, extended by
zero off the top degree. We use positivity on nef tuples and the usual
upper bound obtained by increasing one nef entry at a time. No estimate
for the variation of volume is part of this interface.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Positivity

abbrev V (e : ℕ) := Fin e → ℝ

/-- Numerical intersection rules on one smooth projective model. -/
structure Products (e : ℕ) where
  nef : Set (V e)
  psef : Set (V e)
  included : nef ⊆ psef
  add : ∀ {x y}, x ∈ nef → y ∈ nef → x+y ∈ nef
  scale : ∀ {r : ℝ} {x}, 0 ≤ r → x ∈ nef → r • x ∈ nef
  addE : ∀ {x y}, x ∈ psef → y ∈ psef → x+y ∈ psef
  scaleE : ∀ {r : ℝ} {x}, 0 ≤ r → x ∈ psef → r • x ∈ psef
  deg : List (V e) → ℝ
  symm : ∀ {l t : List (V e)}, l.Perm t → deg l = deg t
  linear : ∀ (a b : ℝ) (x y : V e) l,
    deg ((a • x + b • y) :: l) = a * deg (x :: l) + b * deg (y :: l)
  nonneg : ∀ l, (∀ x ∈ l, x ∈ nef) → 0 ≤ deg l
  upper : ∀ {u}, u ∈ nef → ∀ l, (∀ x ∈ l, x ∈ nef ∧ u - x ∈ psef) →
    deg l ≤ deg (List.replicate l.length u)

namespace Products

variable {e : ℕ} (D : Products e) {x y u : V e} {s : ℝ}

def pow (k : ℕ) (x : V e) (l : List (V e)) : ℝ :=
  D.deg (List.replicate k x ++ l)

theorem step (k : ℕ) (x : V e) (l : List (V e)) :
    D.pow (k+1) x l = D.pow k x (x :: l) := by
  simp [pow, List.replicate_succ']

theorem expand (k : ℕ) (x y : V e) (a b : ℝ) (l : List (V e)) :
    D.pow (k+1) (a • x + b • y) l =
      a * D.pow k (a • x + b • y) (x :: l) +
      b * D.pow k (a • x + b • y) (y :: l) := by
  have swap (x z : V e) (t : List (V e)) :
      D.pow k z (x :: t) = D.deg (x :: (List.replicate k z ++ t)) :=
    D.symm List.perm_middle
  rw [D.step,swap,swap,swap,D.linear]

theorem nonneg_pow (k : ℕ) (hx : x ∈ D.nef) {l : List (V e)}
    (hl : ∀ z ∈ l, z ∈ D.nef) : 0 ≤ D.pow k x l := by
  apply D.nonneg
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact (List.mem_replicate.mp h).2.symm ▸ hx
  · exact hl _ h

theorem coarse (k : ℕ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hx : x ∈ D.nef) (hy : y ∈ D.nef) {l : List (V e)}
    (hl : ∀ z ∈ l, z ∈ D.nef) :
    (1-s)^k * D.pow k x l ≤ D.pow k ((1-s) • x + s • y) l := by
  have hp := sub_nonneg.mpr ht
  induction k generalizing l with
  | zero => simp [pow]
  | succ k ih =>
    rw [D.expand, D.step, pow_succ', mul_assoc]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (ih (List.forall_mem_cons.mpr ⟨hx,hl⟩)) hp)
      (mul_nonneg hs (D.nonneg_pow _ (D.add (D.scale hp hx) (D.scale hs hy))
        (List.forall_mem_cons.mpr ⟨hy,hl⟩)))

/-- Retain both the constant and the linear term in the nef expansion. -/
theorem lower (k : ℕ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hx : x ∈ D.nef) (hy : y ∈ D.nef) {l : List (V e)}
    (hl : ∀ z ∈ l, z ∈ D.nef) :
    (1-s)^(k+1) * D.pow (k+1) x l + ((k:ℝ)+1) * s * (1-s)^k * D.pow k x (y :: l)
      ≤ D.pow (k+1) ((1-s) • x + s • y) l := by
  induction k generalizing l with
  | zero => rw [D.expand,D.step]; simp [pow]
  | succ k ih =>
    rw [D.expand, D.step]
    have a := ih (l := x :: l) (List.forall_mem_cons.mpr ⟨hx,hl⟩)
    have b := D.coarse (k+1) hs ht hx hy (l := y :: l) (List.forall_mem_cons.mpr ⟨hy,hl⟩)
    have ex : D.pow k x (y :: x :: l) = D.pow (k+1) x (y :: l) := by
      rw [D.step]
      exact D.symm ((List.Perm.swap _ _ _).append_left _)
    rw [ex] at a
    have h := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left b hs)
    refine le_trans (le_of_eq ?_) h
    push_cast
    ring

def Below (u x : V e) := x ∈ D.nef ∧ u - x ∈ D.psef

theorem interpolate (hs : 0 ≤ s) (ht : s ≤ 1) (hx : D.Below u x) (hy : D.Below u y) :
    D.Below u ((1-s) • x + s • y) := by
  have hp := sub_nonneg.mpr ht
  refine ⟨D.add (D.scale hp hx.1) (D.scale hs hy.1), ?_⟩
  have ident : u - ((1-s) • x + s • y) = (1-s) • (u-x) + s • (u-y) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [ident]
  exact D.addE (D.scaleE hp hx.2) (D.scaleE hs hy.2)

theorem cap (k : ℕ) (hu : u ∈ D.nef) (hx : D.Below u x)
    {l : List (V e)} (hl : ∀ z ∈ l, D.Below u z) :
    D.pow k x l ≤ D.pow (k+l.length) u [] := by
  have h : ∀ z ∈ List.replicate k x ++ l, D.Below u z := by
    intro z hz
    rcases List.mem_append.mp hz with a|a
    · exact (List.mem_replicate.mp a).2.symm ▸ hx
    · exact hl _ a
  simpa [pow] using D.upper hu _ h

/-- The discarded mixed terms in the subtracted part of the Morse bound
are bounded by a common cap, multiplied by the number of slots and the step. -/
theorem error (k : ℕ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hu : u ∈ D.nef) (hx : D.Below u x) (hy : D.Below u y)
    {l : List (V e)} (hl : ∀ z ∈ l, D.Below u z) :
    D.pow k ((1-s) • x + s • y) l ≤
      (1-s)^k * D.pow k x l + k * s * D.pow (k+l.length) u [] := by
  induction k generalizing l with
  | zero => simp [pow]
  | succ k ih =>
    rw [D.expand, D.step]
    have a := ih (l := x :: l) (List.forall_mem_cons.mpr ⟨hx,hl⟩)
    have b := D.cap k hu (D.interpolate hs ht hx hy) (l := y :: l)
      (List.forall_mem_cons.mpr ⟨hy,hl⟩)
    simp only [List.length_cons, ← add_assoc] at a b
    rw [Nat.add_right_comm k 1]
    have h := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left b hs)
    have hn := D.nonneg_pow (k+l.length+1) hu (l := []) (by simp)
    refine h.trans ?_
    push_cast
    have : 0 ≤ (k:ℝ) * s^2 * D.pow (k+l.length+1) u [] :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg s)) hn
    linear_combination this

end Products
end BoxMoments.Positivity
