module

public import BoxMoments.Secants.Parallel

/-!
# A single squared ratio modulo the larger modulus

The shorter divided component is a nonzero integer of size below
the smaller prime. The slope equation makes both components units.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q p r H K n : ℕ} {a b : ℤ} {c d : ZMod q} {x y : Pt} {E : Points}

theorem unit_small (U : Sixth p r q) {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    IsUnit (z : ZMod (testMod p r)) := by
  have hp := U.first.coprime_iff_not_dvd.mpr (fun hd => h.not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd))
  have hr := U.second.coprime_iff_not_dvd.mpr (fun hd => (h.trans U.order).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd))
  exact (unit_iff _ _).mpr ((hp.pow_left 4).mul_left (hr.pow_left 3)).symm

theorem same_line {R : Type*} [CommRing R] {a b A B u v w z : R}
    (hu : IsUnit u) (hw : IsUnit w) (h : a*u+b*v = 0) (h' : A*w+B*z = 0)
    (he : u*z = w*v) : a*B = A*b := by
  apply (hu.mul hw).mul_left_inj.mp
  linear_combination B*w*h - b*u*h' + b*B*he

variable [NeZero q]

theorem Direction.unit (X : Direction p r H K c d x) (U : Sixth p r q)
    (P : Panel c d a b H K (base p r) (p^2) E) (hx : x ∈ E) :
    IsUnit (X.u : ZMod (testMod p r)) := by
  rcases U.half P.area with h | h
  · exact unit_small U X.first (Nat.lt_of_mul_lt_mul_left (X.shortX.trans_le h))
  have hv := unit_small U X.second (Nat.lt_of_mul_lt_mul_left (X.shortY.trans_le h))
  have hh := (red_input U.divides ((P.at_point hx rfl).unitR P.second)).mul hv
  apply isUnit_of_mul_isUnit_right (x := (linX c x : ZMod (testMod p r)))
  rw [eq_neg_of_add_eq_zero_left (X.relation (dvd_refl _))]
  exact hh.neg

theorem squared (U : Sixth p r q) (P : Panel c d a b H K (base p r) (p^2) E)
    (hx : x ∈ E) (hy : y ∈ E) (hm : Paired p r c d E x) (hn : Paired p r c d E y) :
    (x.1 : ZMod (testMod p r))^2 * (y.2:ZMod (testMod p r))^2 =
      (y.1:ZMod (testMod p r))^2 * (x.2:ZMod (testMod p r))^2 := by
  obtain ⟨X⟩ := direction U P hx hm
  obtain ⟨Y⟩ := direction U P hy hn
  have he := X.parallel Y U P hx hy
  have ht := same_line (X.unit U P hx) (Y.unit U P hy) (X.relation (dvd_refl _))
    (Y.relation (dvd_refl _)) (by rw [← Int.cast_mul,← Int.cast_mul,he])
  have hu (z : ZMod q) (hz : IsUnit z) : IsUnit (z.val : ZMod (testMod p r)) :=
    by
      change IsUnit (red (testMod p r) z)
      rw [red_eq U.divides]
      exact hz.map (ZMod.castHom U.divides _)
  apply ((hu c P.first).mul (hu d P.second)).mul_right_inj.mp
  simp only [linX,linY,Int.cast_mul,Int.cast_natCast,Int.cast_pow] at ht
  linear_combination -ht

end BoxMoments.Secants
