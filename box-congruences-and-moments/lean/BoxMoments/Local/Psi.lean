module

public import BoxMoments.Local.Numerator

/-!
# The local function at a tied prime

After clearing x and y the function of (10.8) has numerator
T₀^b y^(2c) and denominator T₀^c x^(2b), where T₀ is the stripped
numerator of the target. The two powers are kept nonnegative.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

def gap (m n : ℕ) := m-n+(n-m)

theorem gap_pos {m n : ℕ} (hne : m ≠ n) : 0 < gap m n := by unfold gap; omega

theorem gap_le {m n D : ℕ} (hm : m ≤ D) (hn : n ≤ D) : gap m n ≤ D := by
  unfold gap; omega

theorem cancel_powers {R : Type*} [CommRing R] {x y : R} {m n : ℕ}
    (hx : IsUnit x) (hy : IsUnit y) (he : x^m*y^n = y^m*x^n) : x^gap m n = y^gap m n := by
  rcases le_total m n with h | h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add]
    apply ((hx.pow m).mul (hy.pow m)).mul_left_cancel
    calc
      _ = y^m * (x^m * x^(n-m)) := by ring
      _ = x^m * (y^m * y^(n-m)) := by rw [← pow_add,← pow_add,Nat.add_sub_of_le h,he]
      _ = _ := by ring
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero]
    apply ((hx.pow n).mul (hy.pow n)).mul_left_cancel
    calc
      _ = (x^n * x^(m-n)) * y^n := by ring
      _ = (y^n * y^(m-n)) * x^n := by rw [← pow_add,← pow_add,Nat.add_sub_of_le h,he]
      _ = _ := by ring

def psiNum (c d : ℤ) (p s m n : ℕ) (z : ℤ × ℤ) :=
  digit c d p s z ^ m * z.2 ^ (2*n)

def psiDen (c d : ℤ) (p s m n : ℕ) (z : ℤ × ℤ) :=
  digit c d p s z ^ n * z.1 ^ (2*m)

def PsiEq (c d : ℤ) (p s m n j : ℕ) (z w : ℤ × ℤ) :=
  ((psiNum c d p s m n z * psiDen c d p s m n w : ℤ) : ZMod (p^j)) =
    ((psiNum c d p s m n w * psiDen c d p s m n z : ℤ) : ZMod (p^j))

variable {c d : ℤ} {p s m n i j : ℕ} {z w : ℤ × ℤ}

theorem PsiEq.down (he : PsiEq c d p s m n i z w) (hj : j ≤ i) :
    PsiEq c d p s m n j z w := restrict he hj

theorem PsiEq.gap_power (he : PsiEq c d p s m n j z w) (hp : p.Prime)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (ha : Agree p j z w) :
    (p : ℤ)^j ∣ digit c d p s z ^ gap m n - digit c d p s w ^ gap m n := by
  rw [← cast_eq_iff,Int.cast_pow,Int.cast_pow]
  apply cancel_powers (hz.order.unit.cast hp _) (hw.order.unit.cast hp _)
  unfold PsiEq psiNum psiDen at he
  push_cast at he
  rw [← ha.first,← ha.second] at he
  apply (((hz.y.cast hp j).pow (2*n)).mul ((hz.x.cast hp j).pow (2*m))).mul_right_cancel
  unfold digit at he
  linear_combination he

theorem PsiEq.square (he : PsiEq c d p s 1 1 j z w) (hp : p.Prime)
    (hz : Clean c d p s z) (hw : Clean c d p s w) :
    (p : ℤ)^j ∣ (z.2*w.1)^2 - (w.2*z.1)^2 := by
  rw [← cast_eq_iff]
  unfold PsiEq psiNum psiDen at he
  simp only [mul_one,pow_one,Int.cast_mul,Int.cast_pow] at he
  push_cast
  apply ((hz.order.unit.cast hp j).mul (hw.order.unit.cast hp j)).mul_left_cancel
  simp only [mul_pow]
  unfold digit at he
  linear_combination he

end BoxMoments.Pairing.Local
