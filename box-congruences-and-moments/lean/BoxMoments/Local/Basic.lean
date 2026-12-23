module

public import BoxMoments.Local.Lifting

/-!
# Integral representatives and congruences at a fixed prime
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {p i j k : ℕ} {x y : ℤ}

def Regular (p : ℕ) (x : ℤ) : Prop := ¬ (p : ℤ) ∣ x

def Exact (p i : ℕ) (x : ℤ) : Prop := (p : ℤ)^i ∣ x ∧ ¬ (p : ℤ)^(i+1) ∣ x

def strip (p i : ℕ) (x : ℤ) := x / (p : ℤ)^i

theorem Regular.cast (hx : Regular p x) (hp : p.Prime) (i : ℕ) :
    IsUnit (x : ZMod (p^i)) := by
  rw [unit_iff]
  exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hx)).symm)

theorem regular_of_unit (hp : p.Prime) (h : IsUnit (x : ZMod p)) : Regular p x := by
  rw [unit_iff] at h
  exact mt Int.natCast_dvd.mp (hp.coprime_iff_not_dvd.mp h.symm)

theorem Regular.unit (hx : Regular p x) (hp : p.Prime) : IsUnit (x : ZMod p) := by
  rw [unit_iff]
  exact (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hx)).symm

theorem Regular.mul (hx : Regular p x) (hy : Regular p y) (hp : p.Prime) : Regular p (x*y) :=
  regular_of_unit hp (by
    rw [Int.cast_mul]
    exact (hx.unit hp).mul (hy.unit hp))

theorem Regular.pow (hx : Regular p x) (hp : p.Prime) (n : ℕ) : Regular p (x^n) :=
  regular_of_unit hp (by
    rw [Int.cast_pow]
    exact (hx.unit hp).pow n)

theorem Exact.restore (hx : Exact p i x) : (p : ℤ)^i * strip p i x = x :=
  Int.mul_ediv_cancel' hx.1

theorem Exact.unit (hx : Exact p i x) : Regular p (strip p i x) := by
  intro h
  apply hx.2
  rw [pow_succ]
  exact (mul_dvd_mul (dvd_refl _) h).trans hx.restore.dvd

theorem exact_mul (hp : p.Prime) (hx : Exact p i x) (hy : Exact p j y) :
    Exact p (i+j) (x*y) ∧ strip p (i+j) (x*y) = strip p i x * strip p j y := by
  have hq : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have he : x*y = (p : ℤ)^(i+j) * (strip p i x * strip p j y) := by
    rw [pow_add,mul_mul_mul_comm ((p : ℤ)^i),hx.restore,hy.restore]
  have hh : Exact p (i+j) (x*y) := by
    rw [he]
    refine ⟨dvd_mul_right _ _,?_⟩
    rw [pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ hq)]
    exact hx.unit.mul hy.unit hp
  exact ⟨hh,mul_left_cancel₀ (pow_ne_zero _ hq) (hh.restore.trans he)⟩

theorem cast_eq_iff (p i : ℕ) (x y : ℤ) :
    (x : ZMod (p^i)) = y ↔ (p : ℤ)^i ∣ x-y := by
  rw [eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub,Int.natCast_pow]

theorem restrict (h : (x : ZMod (p^i)) = y) (hj : j ≤ i) :
    (x : ZMod (p^j)) = y := by
  rw [cast_eq_iff] at h ⊢
  exact (pow_dvd_pow _ hj).trans h

theorem of_dvd (i : ℕ) (h : (p : ℤ)^i ∣ x-y) : (x : ZMod (p^i)) = y :=
  (cast_eq_iff _ _ _ _).mpr h

theorem cancel_at (hp : p.Prime) (hx : Regular p x) {a b : ℤ}
    (h : (p : ℤ)^i ∣ x*(a-b)) : (p : ℤ)^i ∣ a-b := by
  rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [Int.cast_mul] at h
  exact (hx.cast hp _).mul_left_cancel (h.trans (mul_zero _).symm)

end BoxMoments.Pairing.Local
