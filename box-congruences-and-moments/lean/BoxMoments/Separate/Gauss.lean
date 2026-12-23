module

public import BoxMoments.Separate.Norm

/-!
# Separate lower bounds on the two leading valuations

If all positive coefficients of the product vanish modulo p^A, the
largest admissible common radius is at least p^λ, where λ is the
available precision divided by the degree of the product.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Separate

open Pairing.Local

variable {p : ℕ} [Fact p.Prime] {F G : ℤ[X]} {a u v f g : ℕ} {r : ℝ}

theorem prime_large (p : ℕ) [Fact p.Prime] : (1:ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem lower (hf : Exact p u (F.coeff 0)) (r : ℝ) :
    (p:ℝ)^(-(u:ℝ)) ≤ gaussNorm (norm p) ((p:ℝ)^r) F := by
  have h := le_gaussNorm (norm p) F (show (0:ℝ) ≤ (p:ℝ)^r by positivity) 0
  rwa [exact_norm hf,pow_zero,mul_one] at h

theorem upper (hf : Exact p u (F.coeff 0)) (h : ∀ i, 0 < i → (p:ℤ)^a ∣ F.coeff i)
    (hr : 0 ≤ r) (he : r*F.natDegree + u ≤ a) :
    gaussNorm (norm p) ((p:ℝ)^r) F ≤ (p:ℝ)^(-(u:ℝ)) := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (norm p) ((p:ℝ)^r) F
  rw [hi]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [exact_norm hf,pow_zero,mul_one]
  by_cases hn : F.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hn,map_zero,zero_mul]
    positivity
  apply le_trans (mul_le_mul_of_nonneg_right (bound (h i (Nat.pos_of_ne_zero hi))) (by positivity))
  have hp := prime_large p
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity),
    Real.rpow_le_rpow_left_iff hp]
  linarith only [he,mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (le_of_not_gt hn)) hr]

theorem factor_bound (hf : Exact p u (F.coeff 0)) (hg : Exact p v (G.coeff 0))
    (h : ∀ i, 0 < i → (p:ℤ)^a ∣ (F*G).coeff i) (hr : 0 ≤ r)
    (he : r*(F.natDegree+G.natDegree : ℝ) + (u+v) ≤ a) :
    gaussNorm (norm p) ((p:ℝ)^r) F ≤ (p:ℝ)^(-(u:ℝ)) := by
  have hp := prime_large p
  have hc : Exact p (u+v) ((F*G).coeff 0) := by
    rw [mul_coeff_zero]
    exact (exact_mul Fact.out hf hg).1
  have hh := upper hc h hr (by
    rw [Nat.cast_add]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (natDegree_mul_le (p := F) (q := G))) hr) _) he)
  rw [gaussNorm_mul (ultrametric p) (by positivity),Nat.cast_add,neg_add,
    Real.rpow_add (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (p:ℝ)^(-(v:ℝ)) by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (lower hg _) (gaussNorm_nonneg _ _ (by positivity))) hh

theorem leading (hf : Exact p u (F.coeff 0)) (hg : Exact p v (G.coeff 0))
    (h : ∀ i, 0 < i → (p:ℤ)^a ∣ (F*G).coeff i) (hr : 0 ≤ r)
    (he : r*(F.natDegree+G.natDegree : ℝ) + (u+v) ≤ a)
    (hlead : Exact p f F.leadingCoeff) :
    (u:ℝ) + r*F.natDegree ≤ f := by
  have ht := (le_gaussNorm (norm p) F (by positivity) F.natDegree).trans
    (factor_bound hf hg h hr he)
  rw [← leadingCoeff,exact_norm hlead,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_add (by have := prime_large p; positivity),
    Real.rpow_le_rpow_left_iff (prime_large p)] at ht
  linarith

end BoxMoments.Separate
