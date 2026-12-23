module

public import ModularHyperbolas.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unit fibres and the uniform estimate

The integer point `x` below corresponds to the paper's `a + x`.
Using the actual translated point keeps all local conditions unchanged on subboxes.
-/

@[expose] public section

namespace ModularHyperbolas

variable {n q : ℕ}

/-- All integer tuples in a translated box, without residue identification. -/
noncomputable def sites (a : Fin n → ℤ) (H : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Ioc (a i) (a i + H i)

@[simp]
theorem mem_sites {a : Fin n → ℤ} {H : Fin n → ℕ} {x : Fin n → ℤ} :
    x ∈ sites a H ↔ x ∈ box a H := by
  simp [sites, box]

@[simp]
theorem card_sites (a : Fin n → ℤ) (H : Fin n → ℕ) :
    (sites a H).card = volume H := by
  simp [sites, Fintype.card_piFinset, Int.card_Ioc, volume]

/-- The residue map on the box. -/
def productMod (q : ℕ) (x : Fin n → ℤ) : ZMod q := ∏ i, (x i : ZMod q)

/-- The full fibre above a unit target. -/
noncomputable def fibre (a : Fin n → ℤ) (H : Fin n → ℕ) (c : (ZMod q)ˣ) : Finset (Fin n → ℤ) :=
  (sites a H).filter fun x => productMod q x = (c : ZMod q)

@[simp]
theorem mem_fibre {a : Fin n → ℤ} {H : Fin n → ℕ} {x : Fin n → ℤ} {c : (ZMod q)ˣ} :
    x ∈ fibre a H c ↔ x ∈ box a H ∧ productMod q x = (c : ZMod q) := by
  simp [fibre]

/-- The conclusion of Theorem 1.1 in dimension `n`. -/
def UnitBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ (a : Fin n → ℤ) (H : Fin n → ℕ), (∀ i, 0 < H i) →
      ∀ c : (ZMod q)ˣ, ((fibre a H c).card : ℝ) ≤
        C * (volume H : ℝ) ^ ε * (1 + (volume H : ℝ) / q)

end ModularHyperbolas
