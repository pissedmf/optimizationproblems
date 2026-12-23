module

public import BoxMoments.Geometry.Diagonal
public import BoxMoments.Metrics.Size

/-!
# Cost of the fixed base and a projective inverse

The shared coordinates are chosen in the ring of integer sequences
of polynomial growth before taking powers of the family. Only the cost
of the projective inverse can depend on the number of copies.
-/

@[expose] public section

noncomputable section

open Finset Filter MvPolynomial

namespace BoxMoments.LocalHeights

open Geometry Asymptotic

variable {S : Scale} {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}

structure Parameters (S : Scale) where
  k : ℕ
  a : Fin k → S.source

namespace Parameters

variable (P : Parameters S)

def values (i : ℕ) := S.read i ∘ P.a

def base (i : ℕ) (c : κ → ℤ) := Sum.elim (P.values i) c

theorem exists_slope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, Metrics.total (P.values i) ≤ C * Real.log (S.N i) := by
  choose b hb using fun j => Scale.bounds (P.a j)
  refine ⟨∑ j, (b j : ℝ),sum_nonneg fun _ _ => Nat.cast_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi
  rw [sum_mul]
  exact sum_le_sum fun j _ => hInt_bound ((by decide : 1 ≤ (2:ℕ)).trans (S.large i)) (hi j)

def slope := P.exists_slope.choose

theorem nonneg : 0 ≤ P.slope := P.exists_slope.choose_spec.1

theorem budget :
    ∀ᶠ i in U, ∀ c : κ → ℤ, Metrics.total (P.base i c) ≤
      P.slope * Real.log (S.N i) + ∑ j, hInt (c j) := by
  filter_upwards [P.exists_slope.choose_spec.2] with i hi c
  rw [Metrics.total,Fintype.sum_sum_type]
  exact add_le_add hi le_rfl

abbrev Variables (r : ℕ) (ι κ : Type*) := (Fin P.k ⊕ κ) ⊕ (Fin r × ι)

def coordinates (i : ℕ) (x : Fin r → ι → ℤ) (c : κ → ℤ) : P.Variables r ι κ → ℤ :=
  Sum.elim (P.base i c) (fun j => x j.1 j.2)

def weight (r b : ℕ) (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  P.slope + Fintype.card κ * (b:ℝ) + (Fintype.card (Fin r × ι) : ℝ)

theorem weight_pos (r b : ℕ) :
    0 ≤ P.weight r b ι κ := by
  unfold weight
  have := P.nonneg
  positivity

theorem bound (r b : ℕ) :
    ∀ᶠ i in U, ∀ (x : Fin r → ι → ℤ) (c : κ → ℤ), HasSize (S.N i) b x c →
      Metrics.total (P.coordinates i x c) ≤ P.weight r b ι κ * Real.log (S.N i) := by
  filter_upwards [P.budget (κ := κ)] with i hi x c h
  have hm := (show 1 ≤ (2:ℕ) by decide).trans (S.large i)
  have hx : ∑ j : Fin r × ι, hInt (x j.1 j.2) ≤
      (Fintype.card (Fin r × ι) : ℝ) * Real.log (S.N i) := by
    simpa using (parameters (b := 1) (c := fun j : Fin r × ι => x j.1 j.2)
      hm (fun j => by rw [pow_one]; exact h.1 _ _))
  rw [Metrics.total,Fintype.sum_sum_type,weight,add_mul,add_mul]
  exact add_le_add ((hi c).trans (add_le_add le_rfl (parameters hm h.2))) hx

end Parameters

end BoxMoments.LocalHeights
