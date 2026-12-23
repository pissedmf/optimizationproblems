module

public import BoxMoments.Widths.Failure

/-!
# Applying lower-dimensional estimates to a proper subsum

The admissible widths are specified independently of the weights, which
may change under the reduction to a complementary modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ι : Type*} {q d : ℕ} [NeZero q] {ε B : ℝ}

def bound (f : ι → Input q) (J : Finset ι) (ε B : ℝ) :=
  B * widths f J ^ ε * density q (widths f J) * squares f J

omit [NeZero q] in
theorem bound_nonneg (f : ι → Input q) (J : Finset ι) (hb : 0 ≤ B) (ε : ℝ) :
    0 ≤ bound f J ε B :=
  mul_nonneg (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (zero_le_one.trans (width_one _ _)) _))
    (density_nonneg _ _)) (square_nonneg _ _)

omit [NeZero q] in
theorem bound_mono {A : ℝ} (h : A ≤ B) (f : ι → Input q) (J : Finset ι) (ε : ℝ) :
    bound f J ε A ≤ bound f J ε B :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (zero_le_one.trans (width_one _ _)) _))
    (density_nonneg _ _)) (square_nonneg _ _)

variable [Fintype ι] [DecidableEq ι]

def Proper (f : ι → Input q) (ε B : ℝ) :=
  ∀ (J : Finset ι), J.Nonempty → J ≠ univ →
  ∀ (r : ℕ) [NeZero r] (hr : r ∣ q),
    moment (fun i => (f i).reduce hr) J ≤ bound (fun i => (f i).reduce hr) J ε B

omit [NeZero q] in
theorem widths_split (f : ι → Input q) (J : Finset ι) :
    widths f J * widths f Jᶜ = widths f univ := prod_mul_prod_compl _ _

omit [NeZero q] in
theorem squares_split (f : ι → Input q) (J : Finset ι) :
    squares f J * squares f Jᶜ = squares f univ := prod_mul_prod_compl _ _

theorem bound_merge {r : ℕ} [NeZero r] (f : ι → Input q) (J : Finset ι)
    (hr : r ∣ q) (he : d*r = q) (hd : (d:ℝ) ≤ widths f J) (ε B : ℝ) :
    bound (fun i => (f i).positive) J ε B * bound (fun i => (f i).reduce hr) Jᶜ ε B ≤
      bound f univ ε (B^2) := by
  have hu := zero_le_one.trans (width_one f J)
  have hv := zero_le_one.trans (width_one f Jᶜ)
  have hc := coset_scale (q := q) (width_one f J) (width_one f Jᶜ) hd he
  rw [widths_split] at hc
  rw [bound,bound,bound]
  simp only [Input.positive,reduced_widths,reduced_squares]
  calc
    _ = B^2 * (widths f J ^ ε * widths f Jᶜ ^ ε) *
        (density q (widths f J) * density r (widths f Jᶜ)) * (squares f J * squares f Jᶜ) := by ring
    _ ≤ _ := by
      rw [← Real.mul_rpow hu hv,widths_split,squares_split]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans (width_one _ _)) _)))
        (square_nonneg _ _)

theorem bad_estimate {E : Finset (ι → ℤ)} (f : ι → Input q) (J : Finset ι)
    (hj : J.Nonempty) (hj' : J ≠ univ) (h : Proper f ε B)
    (he : E ⊆ box fun i => (f i).s) (hd : d ∣ q) (hsmall : (d:ℝ) ≤ widths f J)
    (ho : ∀ x ∈ E, addOrderOf (subtotal f J x) ∣ d) :
    regionMass f E ≤ bound f univ ε (B^2) := by
  let hr := Nat.div_dvd_of_dvd hd
  let : NeZero (q/d) := ⟨(Nat.pos_of_dvd_of_pos hr (NeZero.pos q)).ne'⟩
  have h₁ := h J hj hj' q (dvd_refl q)
  have h₂ := h Jᶜ (ne_empty_iff_nonempty.mp (by simpa using hj')) (by simpa using hj.ne_empty) _ hr
  exact (bad_split f J he hd ho).trans ((mul_le_mul h₁ h₂ (moment_nonneg _ _)
    ((moment_nonneg _ _).trans h₁)).trans (bound_merge f J hr (Nat.mul_div_cancel' hd) hsmall ε B))

end BoxMoments.Widths
