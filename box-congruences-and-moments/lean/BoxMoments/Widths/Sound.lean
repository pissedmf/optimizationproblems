module

public import BoxMoments.Widths.Proper

/-!
# The full test when every proper subset passes

The allocated lengths are used only in the coefficient tests, so this
argument also handles widths with product greater than the modulus.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {q : ℕ} [NeZero q] {K ε : ℝ}

def Full (f : ι → Input q) :=
  ∀ x ∈ box (fun i => (f i).s), q ≤ 2 * addOrderOf (subtotal f univ x)

def Pass (f : ι → Input q) (x : ι → ℤ) :=
  ∀ J : Finset ι, J.Nonempty → J ≠ univ → widths f J ≤ addOrderOf (subtotal f J x)

theorem pass_count (h : Leading.Tiled (fun _ : ι => 1) 2 ε K) (hq : 1 < q)
    (f : ι → Input q) (hf : Full f) {E : Finset (ι → ℤ)}
    (he : E ⊆ box fun i => (f i).s) (hp : ∀ x ∈ E, Pass f x) (t : ZMod q) :
    ((fibre E (subtotal f univ) t).card:ℝ) ≤
      K * widths f univ ^ ε * density q (widths f univ) := by
  let H (i : ι) := (f i).H
  let c (i : ι) := (f i).c
  let D := RationalData.inverseData (ι := ι) q
  have hh : ∀ i, 1 ≤ sides H i := fun i => (f i).length_one
  obtain ⟨L,hL,hcost⟩ := allocate_lcm hh (m := fun _ => q) (fun _ => NeZero.pos q)
  rw [scale_const hh (NeZero.pos q)] at hcost
  have hden : density q (widths f univ) = (∏ i, sides H i / L i) := hcost.symm
  rw [hden]
  refine h.bound q hq (D.cleared c t) (fun i => (f i).a) H L hL.lower hL.upper _
    ((filter_subset _ _).trans (he.trans (box_sites fun i => (f i).sub.trans
      (units_subset _ _ _)))) ?_
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hu (i : ι) := (f i).units _ (mem_box.mp (he hx) i)
  refine D.good_of_precise c t x ?_ ?_ ?_
  · simpa only [D,RationalData.inverseData,Polynomial.eval_X] using hu
  · rw [show D.phase c = _ from RationalData.inverse_phase c]
    exact ht
  · rw [show D.phase c = _ from RationalData.inverse_phase c]
    intro J hj
    rw [budget_one]
    change vol L J ≤ 2 * (addOrderOf (subtotal f J x):ℝ)
    by_cases hu' : J = univ
    · have hv := hL.subset J
      rw [joint_const q hj] at hv
      refine hv.trans ?_
      rw [hu']
      exact_mod_cast hf x (he hx)
    · have hv : vol L J ≤ widths f J :=
        prod_le_prod₀ (fun i _ => (hL.pos i).le) (fun i _ => hL.upper i)
      exact hv.trans ((hp x hx J hj hu').trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by norm_num)))

theorem pass_bound (h : Leading.Tiled (fun _ : ι => 1) 2 ε K) (hq : 1 < q)
    (f : ι → Input q) (hf : Full f) {E : Finset (ι → ℤ)}
    (he : E ⊆ box fun i => (f i).s) (hp : ∀ x ∈ E, Pass f x) :
    regionMass f E ≤ bound f univ ε K := by
  have hu := zero_le_one.trans (width_one f univ)
  have hh := mul_nonneg (mul_nonneg h.nonneg (Real.rpow_nonneg hu ε)) (density_nonneg q (widths f univ))
  unfold regionMass
  refine (profile_bound _ _ _ (pass_count h hq f hf he hp)).trans ?_
  rw [mass_absolute,bound]
  apply mul_le_mul_of_nonneg_left _ hh
  exact (mass_mono he _).trans_eq (tensor_mass _ _)

end BoxMoments.Widths
