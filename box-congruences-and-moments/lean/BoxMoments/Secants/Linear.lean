module

public import BoxMoments.Secants.Area
public import BoxMoments.Pairing.Curve
public import BoxMoments.Pairing.Combine

/-!
# A reciprocal secant with unit linear terms

Keep the coefficients integral until the final division. Clearing
the denominators at the base point makes the two squares visible.
-/

@[expose] public section

namespace BoxMoments.Secants

open Pairing

variable {q m n : ℕ} {c d t : ZMod q} {x y : Pt}

structure At (c d t : ZMod q) (x : Pt) : Prop where
  left : IsUnit (x.1 : ZMod q)
  right : IsUnit (x.2 : ZMod q)
  value : phase c d x = t

def Same (n : ℕ) (x y : Pt) := (n:ℤ) ∣ y.1-x.1 ∧ (n:ℤ) ∣ y.2-x.2

theorem Same.symm (h : Same n x y) : Same n y x :=
  ⟨by simpa only [neg_sub] using dvd_neg.mpr h.1,
    by simpa only [neg_sub] using dvd_neg.mpr h.2⟩

theorem Same.weaken (h : Same n x y) (hm : m ∣ n) : Same m x y :=
  ⟨(Int.ofNat_dvd.mpr hm).trans h.1,(Int.ofNat_dvd.mpr hm).trans h.2⟩

theorem cancel {a b : ℤ} (h : IsUnit (a : ZMod n)) (hd : (n:ℤ) ∣ a*b) :
    (n:ℤ) ∣ b := by
  rw [unit_iff] at h
  rw [Int.natCast_dvd,Int.natAbs_mul] at hd
  exact Int.natCast_dvd.mpr (h.symm.dvd_of_dvd_mul_left hd)

theorem cancel_pair {a b : ℤ} (h : IsUnit (a : ZMod q)) (hm : m ∣ q) (hn : n ∣ q)
    (hd : (↑(m*n) : ℤ) ∣ a*b) : (↑(m*n) : ℤ) ∣ b := by
  apply cancel _ hd
  rw [unit_iff]
  exact (unit_iff _ _ |>.mp (red_input hm h)).mul_right
    (unit_iff _ _ |>.mp (red_input hn h))

def linX (c : ZMod q) (x : Pt) := (c.val : ℤ) * x.2^2
def linY (d : ZMod q) (x : Pt) := (d.val : ℤ) * x.1^2
def quad (t : ZMod q) (x : Pt) := (t.val : ℤ) * x.1 * x.2

def test (c d t : ZMod q) (x y : Pt) :=
  linX c x * (y.1-x.1) + linY d x * (y.2-x.2) + quad t x * (y.1-x.1) * (y.2-x.2)

variable [NeZero q]

theorem At.unitL (hx : At c d t x) (hc : IsUnit c) : IsUnit (linX c x : ZMod q) := by
  rw [linX,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_pow]
  exact hc.mul (hx.right.pow 2)

theorem At.unitR (hx : At c d t x) (hd : IsUnit d) : IsUnit (linY d x : ZMod q) := by
  rw [linY,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_pow]
  exact hd.mul (hx.left.pow 2)

theorem At.secant (hx : At c d t x) (hy : At c d t y) :
    (q : ℤ) ∣ test c d t x y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [test,linX,linY,quad,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,ZMod.natCast_zmod_val]
  linear_combination
    ((x.2:ZMod q)*y.1+x.1*y.2-x.1*x.2) * (clear_phase hx.left hx.right hx.value) -
      ((x.1:ZMod q)*x.2) * (clear_phase hy.left hy.right hy.value)

theorem At.matching (hx : At c d t x) (hy : At c d t y) (hc : IsUnit c) (hd : IsUnit d)
    (hn : n ∣ q) : ((n:ℤ) ∣ y.1-x.1) ↔ ((n:ℤ) ∣ y.2-x.2) := by
  have h := (Int.ofNat_dvd.mpr hn).trans (hx.secant hy)
  unfold test at h
  constructor
  · intro h₁
    apply cancel (red_input hn (hx.unitR hd))
    exact (dvd_add_right (dvd_mul_of_dvd_right h₁ _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ _) _)).mp h)
  · intro h₂
    apply cancel (red_input hn (hx.unitL hc))
    exact (dvd_add_left (dvd_mul_of_dvd_right h₂ _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_right h₂ _)).mp h)

end BoxMoments.Secants
