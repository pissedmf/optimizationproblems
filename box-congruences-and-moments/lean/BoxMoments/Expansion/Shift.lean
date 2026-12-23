module

public import BoxMoments.Scaling.Maximum
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Taylor expansion around an integral unit

The translation variable and its inverse have integral coefficients.
The inverse is constructed over the valuation ring before passing to
the field, so there is no analytic convergence hypothesis.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Expansion

open Scaling

variable {L : Type*} [Field L] {D : Scale L} {c : L} {b : ℝ}

def shift (c : L) : L[X] →+* PowerSeries L :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom c).toRingHom

theorem shift_C (c a : L) : shift c (C a) = PowerSeries.C a := by
  change ((taylor c (C a) : L[X]) : PowerSeries L) = _
  rw [taylor_C,coe_C]

theorem shift_X (c : L) : shift c X = PowerSeries.X + PowerSeries.C c := by
  change ((taylor c X : L[X]) : PowerSeries L) = _
  rw [taylor_X,Polynomial.coe_add,coe_X,coe_C]

theorem coeff_shift (c : L) (p : L[X]) (n : ℕ) :
    PowerSeries.coeff n (shift c p) = (taylor c p).coeff n :=
  coeff_coe _ _

theorem constant_shift (c : L) (p : L[X]) :
    PowerSeries.constantCoeff (shift c p) = p.eval c := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_shift,taylor_coeff_zero]

theorem translate_high (hc : D.high c 0) : D.series.high (shift c X) 0 := by
  rw [shift_X]
  refine D.series.add ?_ (D.constant hc)
  intro n
  rw [PowerSeries.coeff_X]
  split
  · exact D.one
  exact D.zero _

theorem translate_inv (hc : D.Exact c 0) :
    ∃ v : PowerSeries L, D.series.high v 0 ∧ shift c X * v = 1 := by
  have hu := (D.unit_iff (D.inside hc.high)).mpr hc
  rw [Scale.red,Ne,IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff,not_not] at hu
  have hv : IsUnit (PowerSeries.X + PowerSeries.C (D.inside hc.high)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_add,PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C,zero_add]
    exact hu
  obtain ⟨v,he⟩ := isUnit_iff_exists_inv.mp hv
  refine ⟨PowerSeries.map D.ring.subtype v,?_,?_⟩
  · intro n
    rw [PowerSeries.coeff_map]
    exact D.nonnegative _
  have hm := congrArg (PowerSeries.map D.ring.subtype) he
  rw [map_mul,map_add,PowerSeries.map_X,PowerSeries.map_C,map_one] at hm
  rw [shift_X]
  exact hm

theorem shift_high (hc : D.high c 0) {p : L[X]}
    (hp : ∀ n, D.high (p.coeff n) b) : D.series.high (shift c p) b := by
  rw [p.as_sum_range_C_mul_X_pow,map_sum]
  refine D.series.sum fun i _ => ?_
  rw [map_mul,map_pow,shift_C]
  exact D.series.lower (D.series.mul (D.constant (hp i))
    (D.series.pow i (translate_high hc))) (by simp)

theorem low_coeff {p : L[X]} {K : ℕ} (hp : p ≠ 0)
    (hr : rootMultiplicity c p ≤ K) :
    ∃ n ≤ K, (taylor c p).coeff n ≠ 0 := by
  by_contra! hh
  have hd : X ^ (K+1) ∣ taylor c p := X_pow_dvd_iff.mpr fun n hn => hh n (by omega)
  have he := map_dvd (taylorAlgHom (-c)) hd
  rw [map_pow] at he
  change (taylor (-c) X) ^ (K+1) ∣ taylor (-c) (taylor c p) at he
  rw [taylor_X,map_neg,← sub_eq_add_neg,taylor_taylor,neg_add_cancel,taylor_zero] at he
  exact (rootMultiplicity_le_iff hp c K).mp hr he

end BoxMoments.Expansion
