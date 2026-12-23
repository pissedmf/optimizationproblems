module

public import BoxMoments.Pairing.Injective

/-!
# The sharp determinant bound in a translated box

Place the point with middle first coordinate at the vertex of the
triangle. The two horizontal distances then add to at most H - 1.
-/

@[expose] public section

namespace BoxMoments.Secants

abbrev Pt := ℤ × ℤ

def det (x y z : Pt) :=
  (y.1-x.1)*(z.2-x.2)-(z.1-x.1)*(y.2-x.2)

variable {H K : ℕ} {a b : ℤ} {x y z : Pt}

def Inside (a b : ℤ) (H K : ℕ) (x : Pt) :=
  x.1 ∈ interval a H ∧ x.2 ∈ interval b K

theorem ordered (hx : Inside a b H K x) (hy : Inside a b H K y)
    (hz : Inside a b H K z) (h : x.1 ≤ y.1) (g : y.1 ≤ z.1) :
    |det x y z| < (H:ℤ)*K := by
  simp only [Inside,mem_interval] at hx hy hz
  have h₁ : |z.2-y.2| ≤ (K:ℤ) := abs_le.mpr (by omega)
  have h₂ : |y.2-x.2| ≤ (K:ℤ) := abs_le.mpr (by omega)
  calc
    _ = |(y.1-x.1)*(z.2-y.2)-(z.1-y.1)*(y.2-x.2)| := by unfold det; ring_nf
    _ ≤ |(y.1-x.1)*(z.2-y.2)| + |(z.1-y.1)*(y.2-x.2)| := abs_sub _ _
    _ ≤ (y.1-x.1)*(K:ℤ)+(z.1-y.1)*(K:ℤ) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr g)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by omega))
        (mul_le_mul_of_nonneg_left h₂ (by omega))
    _ = (z.1-x.1)*(K:ℤ) := by ring
    _ < _ := mul_lt_mul_of_pos_right (by omega) (by omega)

theorem area (hx : Inside a b H K x) (hy : Inside a b H K y) (hz : Inside a b H K z) :
    |det x y z| < (H:ℤ)*K := by
  rcases le_total x.1 y.1 with h | h
  · rcases le_total y.1 z.1 with g | g
    · exact ordered hx hy hz h g
    rcases le_total x.1 z.1 with k | k
    · rw [show det x y z = -det x z y by unfold det; ring,abs_neg]
      exact ordered hx hz hy k g
    rw [show det x y z = det z x y by unfold det; ring]
    exact ordered hz hx hy k h
  rcases le_total x.1 z.1 with g | g
  · rw [show det x y z = -det y x z by unfold det; ring,abs_neg]
    exact ordered hy hx hz h g
  rcases le_total y.1 z.1 with k | k
  · rw [show det x y z = det y z x by unfold det; ring]
    exact ordered hy hz hx k g
  rw [show det x y z = -det z y x by unfold det; ring,abs_neg]
  exact ordered hz hy hx k h

theorem collinear {n : ℕ} (hx : Inside a b H K x) (hy : Inside a b H K y)
    (hz : Inside a b H K z) (hv : H*K ≤ n) (hd : (n:ℤ) ∣ det x y z) :
    det x y z = 0 := by
  have h := (area hx hy hz).trans_le (show (H:ℤ)*K ≤ n by exact_mod_cast hv)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]
    exact h)

end BoxMoments.Secants
