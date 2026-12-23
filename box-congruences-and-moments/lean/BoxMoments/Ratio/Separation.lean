module

public import BoxMoments.Ratio.Homogeneous

/-!
# The valuation consequence of the homogeneous polynomial certificate
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local.Ratio

variable {p d j k Δ B : ℕ} {P : ℤ[X]} {z w : ℤ × ℤ}

theorem same_of_approx (hp : p.Prime) (hz : Regular p z.2) (hw : Regular p w.2)
    (hj : d+k ≤ j) (he : (p : ℤ)^(d+k) ∣ approx p j d w - approx p j d z) :
    Same (p^k) z w := by
  have h₁ := (pow_dvd_pow (p : ℤ) hj).trans (approx_spec (j := j) (d := d) hp hz)
  have h₂ := (pow_dvd_pow (p : ℤ) hj).trans (approx_spec (j := j) (d := d) hp hw)
  have hh : (p : ℤ)^(d+k) ∣ (p : ℤ)^d * (z.1*w.2-w.1*z.2) := by
    have ht := dvd_sub (dvd_sub (dvd_mul_of_dvd_left h₁ w.2) (dvd_mul_of_dvd_left h₂ z.2))
      (dvd_mul_of_dvd_left he (z.2*w.2))
    exact ht.trans (dvd_of_eq (by ring))
  rw [pow_add,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))] at hh
  exact of_dvd _ hh

/-- Return labels of the unit parts. No count of the multiplicities
of the pairs (z₁,z₂) is needed. -/
theorem hom_marks (d : ℕ) (hp : p.Prime) (hb : Bezout P Δ) (hΔ : 0 < Δ)
    (h0 : P.coeff 0 ≠ 0) (hB : 0 < B) (hl : P.natDegree ≤ B) (hΔ' : Δ^2 ≤ B)
    (hk : 0 < k) (hj : k + ord p Δ + ord p (P.coeff 0).natAbs ≤ j) :
    ∃ l : ℤ × ℤ → Fin B, ∀ z w : ℤ × ℤ, Regular p z.2 → Regular p w.2 →
      (p : ℤ)^j ∣ hom P ((p : ℤ)^d*z.1) z.2 →
      (p : ℤ)^j ∣ hom P ((p : ℤ)^d*w.1) w.2 →
      l z = l w → Same (p^k) z w := by
  obtain ⟨l,hl⟩ := root_marks hp hb hΔ hB hl hΔ' (show 0 < j by omega)
  refine ⟨fun z => l (approx p j d z),?_⟩
  intro z w hz hw hu hv he
  have h₁ := root_of_hom hp hz hu (approx_spec hp hz)
  have h₂ := root_of_hom hp hw hv (approx_spec hp hw)
  have hd := offset_bound hp h0 (by omega) hz h₁
  exact same_of_approx hp hz hw (by omega) (root_unique hp hb hΔ h₁ h₂
    (hl _ _ h₁ h₂ he) (by omega))

end BoxMoments.Pairing.Local.Ratio
