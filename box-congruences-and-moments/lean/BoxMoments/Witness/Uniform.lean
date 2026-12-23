module

public import BoxMoments.Witness.Order

/-!
# A uniform order bound for the path test

Both the number of integral tests and the number of affine charts
are finite. A single integer therefore works for all valuation
filtrations and all specializations.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Witness

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K : ℕ}
  {R : Type} [CommRing R]

def OnChart (D : Orders R) (ψ : Chart Λ K →+* R) (b : ℝ) :=
  (∀ j : Vars Λ, D.high (ψ (C (X j))) (-b)) ∧
  ∀ s, D.high (ψ (X s)) (-b)

omit [Fintype ι] in
theorem chart_cost (f : Chart Λ K) :
    ∃ n : ℕ, ∀ (R : Type) [CommRing R] (D : Orders R) (ψ : Chart Λ K →+* R)
      (b : ℝ), 0 ≤ b → OnChart D ψ b → D.high (ψ f) (-(n : ℝ)*b) := by
  apply polynomial_cost f (fun _ _ D ψ b => OnChart D ψ b)
  · intro g
    let T := fun (R : Type) [CommRing R] (D : Orders R) (φ : Base Λ →+* R) (b : ℝ) =>
      ∀ j, D.high (φ (X j)) (-b)
    have hc (z : ℤ) : ∃ n : ℕ, ∀ (R : Type) [CommRing R] (D : Orders R)
        (φ : Base Λ →+* R) (b : ℝ), 0 ≤ b → T R D φ b →
        D.high (φ (C z)) (-(n : ℝ)*b) := by
      refine ⟨0,fun R _ D φ b _ _ => ?_⟩
      rw [show (C z : Base Λ) = z from map_intCast C z,map_intCast]
      simpa using D.integer z
    obtain ⟨n,hn⟩ := polynomial_cost g T hc (fun j _ _ _ _ _ _ ht => ht j)
    exact ⟨n,fun R _ D ψ b hb ht => hn R D (ψ.comp C) b hb ht.1⟩
  exact fun j _ _ _ _ _ _ ht => ht.2 j

def GoodCost (B : Base Λ) (s : Index ι K) (n : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] (D : Orders R) (ψ : Chart Λ K →+* R)
    (b t : ℝ), 0 ≤ b → OnChart D ψ b →
    (∀ j, D.high (ψ (equations Λ s j)) t) → D.high (ψ (C B)) (t - n*b)

theorem GoodCost.mono {B : Base Λ} {s : Index ι K} {n m : ℕ}
    (h : GoodCost B s n) (hle : n ≤ m) : GoodCost B s m := by
  intro R _ D ψ b t hb hc he
  exact D.lower (h R D ψ b t hb hc he)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hb) _)

theorem good_cost {B : Base Λ} (hB : B ∈ tests Λ K) (s : Index ι K) :
    ∃ n, GoodCost B s n := by
  obtain ⟨I,Q,hQ⟩ := identity hB s
  choose n hn using fun j => chart_cost (Q j)
  refine ⟨I.sup n,fun R _ D ψ b t hb hc he => ?_⟩
  rw [hQ,map_sum]
  apply D.sum
  intro j hj
  rw [map_mul]
  apply D.lower (D.mul (hn j R D ψ b hb hc) (he j))
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_sup (f := n) hj) :
    (n j : ℝ) ≤ I.sup n) hb
  linarith

theorem uniform (Λ : Finset (ι → ℕ)) (K : ℕ) :
    ∃ n : ℕ, ∀ B ∈ tests Λ K, ∀ s : Index ι K, GoodCost B s n := by
  classical
  choose n hn using fun (B : tests Λ K) (s : Index ι K) => good_cost B.property s
  refine ⟨univ.sup fun B => univ.sup (n B),fun B hB s => (hn ⟨B,hB⟩ s).mono ?_⟩
  exact (le_sup (f := n ⟨B,hB⟩) (mem_univ s)).trans
    (le_sup (f := fun b => univ.sup (n b)) (mem_univ _))

end BoxMoments.Witness
