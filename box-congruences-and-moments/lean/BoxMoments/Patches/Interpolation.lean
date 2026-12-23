module

public import BoxMoments.Patches.Norm

/-!
# Interpolation about a node with minimal denominator

Choose x minimizing the product of its distances to the other nodes.
At radii no larger than the nearest other node, the product of the
numerator bounds in each Lagrange basis polynomial is at most the
corresponding denominator. This avoids a choice of roots in a completion.
-/

@[expose] public section

noncomputable section

open Finset Polynomial IsAbsoluteValue

namespace BoxMoments.Patch

variable (v : ℚ → ℚ) [IsAbsoluteValue v]

def distances (s : Finset ℤ) (x : ℤ) := ∏ j ∈ s.erase x, v ((x : ℚ) - j)

theorem distances_pos (s : Finset ℤ) (x : ℤ) : 0 < distances v s x := by
  apply prod_pos
  intro j hj
  exact (abv_pos v).mpr (sub_ne_zero.mpr (Int.cast_injective.ne (mem_erase.mp hj).1.symm))

def majorant (x : ℤ) (R : ℚ) (j : ℤ) := max R (v ((x : ℚ)-j))

variable {v} {s : Finset ℤ} {x i : ℤ} {R B k a r : ℚ} {P : ℚ[X]}

omit [IsAbsoluteValue v] in
theorem majorant_own (hR : ∀ j ∈ s.erase x, R ≤ v ((x : ℚ)-j)) :
    (∏ j ∈ s.erase x, majorant v x R j) = distances v s x :=
  prod_congr rfl fun j hj => max_eq_right (hR j hj)

theorem majorant_bound (hx : x ∈ s) (hi : i ∈ s)
    (hR : ∀ j ∈ s.erase x, R ≤ v ((x : ℚ)-j)) :
    (∏ j ∈ s.erase i, majorant v x R j) ≤ distances v s x := by
  rw [← majorant_own hR]
  rcases eq_or_ne i x with rfl | hne
  · exact le_rfl
  rw [← prod_erase_mul (s.erase i) _ (mem_erase.mpr ⟨hne.symm,hx⟩),
    ← prod_erase_mul (s.erase x) _ (mem_erase.mpr ⟨hne,hi⟩), erase_right_comm]
  apply mul_le_mul_of_nonneg_left
  · rw [majorant, sub_self, abv_zero v, majorant]
    exact max_le_max_left _ (abv_nonneg _ _)
  · exact prod_nonneg fun j _ => (abv_nonneg v _).trans (le_max_right _ _)

theorem basis_bound (hk : Addition v k) (hx : x ∈ s)
    (hmin : ∀ j ∈ s, distances v s x ≤ distances v s j) (hi : i ∈ s)
    (hR : ∀ j ∈ s.erase x, R ≤ v ((x : ℚ)-j))
    (ha : ∀ j ∈ s, v (a-j) ≤ majorant v x R j) (hr : v r ≤ R) :
    Bounded v ((Lagrange.basis s (fun j : ℤ => (j : ℚ)) i).comp (affine a r))
      (k^(s.card-1)) := by
  have h1 := Bounded.divisor_product hk (s.erase i) (fun j : ℤ => (j : ℚ))
    (majorant v x R) (fun j hj => ha j (mem_of_mem_erase hj))
    (fun j _ => hr.trans (le_max_left _ _)) i
  rw [card_erase_of_mem hi, prod_div_distrib] at h1
  apply h1.weaken
  exact mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hk.one) _)
    ((div_le_one₀ (distances_pos v s i)).mpr ((majorant_bound hx hi hR).trans (hmin i hi)))

/-- Simultaneous bounds for every coefficient after a translation and scaling.
The same choice of centre works for all polynomials of the indicated degree. -/
theorem interpolate_bound (hk : Addition v k) (hx : x ∈ s)
    (hmin : ∀ j ∈ s, distances v s x ≤ distances v s j)
    (hR : ∀ j ∈ s.erase x, R ≤ v ((x : ℚ)-j))
    (ha : ∀ j ∈ s, v (a-j) ≤ majorant v x R j) (hr : v r ≤ R)
    (hd : P.natDegree < s.card) (hv : ∀ j ∈ s, v (P.eval j) ≤ B) :
    Bounded v (P.comp (affine a r)) (k^s.card * (B * k^(s.card-1))) := by
  have he : P.degree < (s.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
  have hB := (abv_nonneg v _).trans (hv x hx)
  have hk' := zero_le_one.trans hk.one
  rw [Lagrange.eq_interpolate (v := fun j : ℤ => (j : ℚ))
    Int.cast_injective.injOn he, Lagrange.interpolate_apply, Polynomial.sum_comp]
  refine Bounded.sum hk (mul_nonneg hB (pow_nonneg hk' _)) s _ fun i hi => ?_
  rw [mul_comp, C_comp]
  exact ((basis_bound hk hx hmin hi hR ha hr).scale _).weaken
    (mul_le_mul_of_nonneg_right (hv _ hi) (pow_nonneg hk' _))

end BoxMoments.Patch
