module

public import BoxMoments.LocalHeights.Arithmetic
public import BoxMoments.Geometry.Fixed

/-!
# Integral coordinates and truncated boundary contact

At a prime where the map and boundary spread, the specialized pair
of homogeneous coordinates is a projective point. The equality to an
integral affine value forces its second coordinate to be nonzero.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Geometry

variable {Ω J : Type*}

/-- The reduction of a morphism to the projective line. -/
structure Reduction (p : ℕ) (x : ℤ) where
  u : ZMod p
  v : ZMod p
  projective : u ≠ 0 ∨ v ≠ 0
  affine : u = x * v

theorem Reduction.finite {p : ℕ} {x : ℤ} (a : Reduction p x) : a.v ≠ 0 := by
  intro h
  have hu : a.u = 0 := by rw [a.affine,h,mul_zero]
  exact a.projective.elim (fun he => he hu) (fun he => he h)

/-- The spread of the union of the pole divisors. -/
structure Boundary (x : Ω → J → ℤ) (N : Ω → ℝ) where
  bad : Finset ℕ
  contacts : Ω → Finset ℕ
  count : ∀ z, N z = ∑ p ∈ contacts z, Real.log (p:ℝ)
  prime : ∀ z, ∀ p ∈ contacts z, p.Prime
  reduces : ∀ z p, p.Prime → p ∉ bad → ∀ j, Reduction p (x z j)
  union : ∀ z p, ∀ h : p ∈ contacts z, ∀ hp : p ∉ bad,
    ∃ j, (reduces z p (prime z p h) hp j).v = 0

variable {x : Ω → J → ℤ} {N : Ω → ℝ}

theorem Boundary.subset (D : Boundary x N) (z : Ω) : D.contacts z ⊆ D.bad := by
  intro p hp
  by_contra he
  obtain ⟨j,hj⟩ := D.union z p hp he
  exact (D.reduces z p (D.prime z p hp) he j).finite hj

theorem Boundary.bound (D : Boundary x N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, N z ≤ C := by
  let f (p : ℕ) := max 0 (Real.log (p:ℝ))
  have hf : ∀ p, 0 ≤ f p := fun _ => le_max_left _ _
  refine ⟨∑ p ∈ D.bad, f p,sum_nonneg fun _ _ => hf _,fun z => ?_⟩
  rw [D.count]
  exact (sum_le_sum (fun (p : ℕ) _ => show Real.log (p:ℝ) ≤ f p from le_max_right _ _)).trans
    (sum_le_sum_of_subset_of_nonneg (D.subset z) (fun _ _ _ => hf _))

end BoxMoments.LocalHeights
