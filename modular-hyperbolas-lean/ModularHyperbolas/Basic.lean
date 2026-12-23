module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Integer sites in translated boxes

Translations are separate from lengths. All counting is on integer tuples, even when
the corresponding map to residues is many-to-one.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n : ℕ}

/-- A box with integer origin `a`, open on the left and closed on the right. -/
def box (a : Fin n → ℤ) (H : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {x | ∀ i, a i < x i ∧ x i ≤ a i + (H i : ℤ)}

/-- The number of integer sites in a box. -/
def volume (H : Fin n → ℕ) : ℕ := ∏ i, H i

/-- The weighted volume used for coordinate degree bounds `d`. -/
def weightedVolume (d H : Fin n → ℕ) : ℕ := ∏ i, H i ^ d i

@[simp]
theorem weightedVolume_one (H : Fin n → ℕ) :
    weightedVolume (fun _ => 1) H = volume H := by
  simp [weightedVolume, volume]

end ModularHyperbolas
