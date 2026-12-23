module

public import BoxMoments.Triangles.Cubes

/-!
# The spare digits in a three-cube record

Only one factor of each outer prime is possible. The parameter
set injects into the residue field of the smallest prime.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {E : Points} {p r s X Y Z G k d : ℕ} {α : ℝ}

theorem Cubes.coprime (h : T.Cubes p r s) :
    p.Coprime s ∧ p.Coprime r ∧ s.Coprime r := by
  have he {n : ℕ} : n ∣ n^2 := dvd_pow_self _ (by decide)
  have hp : p ∣ T.M := he.trans (dvd_of_eq h.M.symm)
  exact ⟨(T.ml.of_dvd_left hp).of_dvd_right h.prices.ld,
    (T.mr.of_dvd_left hp).of_dvd_right h.prices.rd,
    (T.lr.of_dvd_left h.prices.ld).of_dvd_right h.prices.rd⟩

namespace Record

variable (U : Record T E d p r s X Y Z)

theorem pos : 0 < total U.V :=
  Nat.mul_pos (Nat.mul_pos (lead_pos U.moves.x) (lead_pos U.moves.y)) (lead_pos U.moves.z)

theorem tiny : total U.V < p*r*s := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le d |>.trans_lt U.many)
  simpa using U.small i hi i hi

theorem missing {q : ℕ} (hq : p ≤ q) : ¬q*(r*s) ∣ total U.V := by
  intro h
  apply U.tiny.not_ge
  rw [mul_assoc]
  exact (Nat.mul_le_mul_right _ hq).trans (Nat.le_of_dvd U.pos h)

theorem first_digit (h : T.Cubes p r s) : ¬p ∣ total U.V := by
  obtain ⟨hs,hr,_⟩ := h.coprime
  exact fun hp => U.missing le_rfl ((hr.mul_right hs).mul_dvd_of_dvd_of_dvd hp U.divisor)

theorem outer_digits (h : T.Cubes p r s) : ¬s^2 ∣ total U.V ∧ ¬r^2 ∣ total U.V := by
  have hd := (dvd_mul_right _ _).trans U.divisor
  have he := (dvd_mul_left _ _).trans U.divisor
  have hc := h.coprime.2.2
  constructor
  · intro hs
    apply U.missing h.ps
    convert! (hc.pow_left 2).mul_dvd_of_dvd_of_dvd hs hd using 1
    ring
  intro hr
  apply U.missing h.pr
  convert! (hc.symm.pow_left 2).mul_dvd_of_dvd_of_dvd hr he using 1
  ring

theorem clean (h : T.Cubes p r s) :
    ¬p ∣ U.V.X.leadingCoeff.natAbs ∧ ¬p ∣ U.V.Y.leadingCoeff.natAbs := by
  exact ⟨fun hd => U.first_digit h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _),
    fun hd => U.first_digit h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)⟩

theorem equal_degree (h : T.Cubes p r s) : U.V.X.natDegree = U.V.Y.natDegree := by
  have hp := (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans (dvd_of_eq h.M.symm)
  have hd := (Int.ofNat_dvd.mpr (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))).trans h.flat
  rcases lt_trichotomy U.V.X.natDegree U.V.Y.natDegree with he|he|he
  · exact ((U.clean h).2 (Edge.higher ((T.center.swap_iff _ _).mpr U.V.center) he hp hd)).elim
  · exact he
  exact ((U.clean h).1 (Edge.higher U.V.center he hp hd)).elim

theorem span : Spread U.V.nodes id p := by
  intro i hi j hj
  have hd := Nat.le_of_dvd U.pos U.divisor
  apply Nat.lt_of_mul_lt_mul_left (a := r*s)
  calc
    _ ≤ total U.V * ((i-j).natAbs+1)^3 := by
      apply Nat.mul_le_mul hd
      exact (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    _ < p*r*s := U.small i hi j hj
    _ = _ := by ring

end Record

end BoxMoments.Periods.Triangle
