module

public import BoxMoments.Obstruction.Strip

/-!
# A common lower bound on the size of every nonzero period
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods

def height (w : Triple) := max (one w).natAbs (max (two w).natAbs (three w).natAbs)

def Safe (P T p r s : ℕ) (a : Parameters) :=
  ∀ w, w ≠ 0 → Single p r s a w → P^6*T < height w

variable {P T p r s : ℕ} {a : Parameters} {x w : Triple}

theorem Scaled.nonzero (h : Scaled p r s w x) (hw : w ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hw (Prod.ext (h.first.trans (mul_zero _))
    (Prod.ext (h.second.trans (mul_zero _)) (h.third.trans (mul_zero _))))

theorem Scaled.window (h : Primes P p r s) (hx : Scaled p r s w x)
    (hw : height w ≤ P^6*T) : Window P T x := by
  rw [height,max_le_iff,max_le_iff,hx.first,hx.second,hx.third] at hw
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hw
  have hp : 0 < P := by have := h.odd; omega
  have hm := Nat.pow_le_pow_left h.lowP 2
  have hn := Nat.pow_le_pow_left h.lowR 3
  have hk := Nat.pow_le_pow_left h.lowS 3
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp 2) (pow_pos hp 3))
    exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hk)).trans hw.1).trans_eq (by ring)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp 2) (pow_pos hp 3))
    exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hn)).trans hw.2.1).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp 3) (pow_pos hp 3))
  exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hk)).trans hw.2.2).trans_eq (by ring)

theorem safe (h : Primes P p r s) (ha : ¬Bad P T p r s a) : Safe P T p r s a := by
  intro w hw hs
  obtain ⟨x,hx⟩ := hs.scaled h
  exact lt_of_not_ge fun hl => ha ⟨x,hx.nonzero hw,hx.window h hl,hs.tests h hx⟩

theorem all_three (h : Primes P p r s) (ht : T < P) (hv : 3*(2*T+1)^3 < P-1) :
    ∃ a ∈ choices P, Safe P T p r s a ∧ Safe P T r s p (rotate a) ∧
      Safe P T s p r (rotate (rotate a)) := by
  obtain ⟨a,ha,hp,hr,hs⟩ := exists_safe h ht hv
  exact ⟨a,ha,safe h hp,safe h.turn hr,safe h.turn.turn hs⟩

end BoxMoments.Obstruction
