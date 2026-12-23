module

public import BoxMoments.Cluster.Products

/-!
# The local obstruction to an escaping deformation

The pole allowance b at the frozen point, the contact order T and
the gain g of a displacement are related by the universal witness
bound. When the parameters are integral the same statement excludes
a jet of an exact identity.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace BoxMoments.Cluster

open Witness Systems

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K C₀ : ℕ}
  {L : Type} [Field L] [IsAlgClosed L] {D : Gauge L}
  {x u : ι → PowerSeries L} {c : Entries Λ → PowerSeries L} {g b T : ℝ}

def origin (c : Entries Λ → PowerSeries L) (x : ι → PowerSeries L) :=
  params (constantCoeff ∘ c) (constantCoeff ∘ x)

structure Expansion (D : Gauge L) (c : Entries Λ → PowerSeries L)
    (x u : ι → PowerSeries L) (b T : ℝ) : Prop where
  nonneg : 0 ≤ b
  coeffs : ∀ j, D.series.high (c j) (-b)
  site : ∀ i, D.series.high (x i) (-b)
  equations : ∀ j, D.series.high (value c j (x+u)) T

omit [IsAlgClosed L] in
theorem Expansion.adjust (h : Expansion D c x u b T) (hjet : Jet D K u g)
    {t : L} (ht : D.high t (g/K)) (ha : ∀ s : Index ι K, D.high (entry u s * t ^ (s.2.val+1)) 0)
    (j : Λ) (n : ℕ) :
    D.high ((eqn (origin c x) j (Path.paths (frozen K x u t))).coeff n)
      (min T (g/K + -((degree Λ : ℝ)+1)*b)) := by
  have hd := div_nonneg hjet.positive.le (Nat.cast_nonneg (α := ℝ) K)
  have hh : D.series.high (rescale t (value c j (x+u))) T := (rescaled (h.equations j) ht hd).left
  rw [map_value] at hh
  have hw := close_value (D := D.series) (c := rescale t ∘ c) (c' := C ∘ constantCoeff ∘ c)
    (x := rescale t ∘ (x+u)) (x' := fun i => (Path.paths (frozen K x u t) i : PowerSeries L))
    h.nonneg (fun k => rescaled (h.coeffs k) ht hd) (hjet.freeze h.nonneg h.site ht ha) j
  rw [← Polynomial.coeff_coe,origin,frozen_value]
  exact hw.transfer hh n

theorem obstruction (hc : Estimate Λ K C₀) (h : Expansion D c x u b T) (hjet : Jet D K u g)
    (hw : ∃ B ∈ Witness.tests Λ K, ∀ r, b < r → ¬D.high (origin c x B) r) :
    min T (g/K - ((degree Λ : ℝ)+1)*b) ≤ C₀*b := by
  obtain ⟨t,ht,ha,s,hs⟩ := hjet.normalize
  rw [sub_eq_add_neg,← neg_mul]
  refine hc L D.toOrders _ (frozen K x u t) _ _ h.nonneg ?_ hw ?_ ?_ ?_
    (h.adjust hjet ht ha)
  · rintro (j|i)
    · change D.high (Witness.coeff (origin c x) j) _
      rw [origin,param_coeff,Function.comp_apply,← coeff_zero_eq_constantCoeff]
      exact h.coeffs j 0
    change D.high (point (origin c x) i) _
    rw [origin,param_point,Function.comp_apply,← coeff_zero_eq_constantCoeff]
    exact h.site i 0
  · intro i
    rw [hjet.initial,origin,param_point]
    rfl
  · intro j
    rw [positive_slot]
    exact ha j
  exact ⟨s,1,D.one,by rw [positive_slot,hs,one_mul]⟩

end BoxMoments.Cluster
