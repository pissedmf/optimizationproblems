module

public import BoxMoments.Periods.Frame

/-!
# Dividing the period along a primitive direction

For a linear term z with modulus m we retain gcd(m,z) on the
projection and use the complementary factor for the lift. On the
central edge the latter must also contain F.
-/

@[expose] public section

namespace BoxMoments.Periods

def cut (m : ℕ) (z : ℤ) := Nat.gcd m z.natAbs
def rest (m : ℕ) (z : ℤ) := m / cut m z

variable {m n k : ℕ} {z : ℤ}

theorem cut_dvd (m : ℕ) (z : ℤ) : cut m z ∣ m := Nat.gcd_dvd_left _ _

theorem cut_int (m : ℕ) (z : ℤ) : (cut m z:ℤ) ∣ z :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)

theorem rest_dvd (m : ℕ) (z : ℤ) : rest m z ∣ m := Nat.div_dvd_of_dvd (cut_dvd _ _)

theorem cut_rest (m : ℕ) (z : ℤ) : cut m z * rest m z = m :=
  Nat.mul_div_cancel' (cut_dvd _ _)

theorem rest_pos (hm : 0 < m) (z : ℤ) : 0 < rest m z :=
  Nat.pos_of_dvd_of_pos (rest_dvd _ _) hm

theorem rest_iff (hm : 0 < m) : rest m z ∣ k ↔ (m:ℤ) ∣ z*k := by
  rw [rest,Nat.div_dvd_iff_dvd_mul (cut_dvd _ _) (Nat.pos_of_dvd_of_pos (cut_dvd _ _) hm),
    cut,Nat.dvd_gcd_mul_iff_dvd_mul,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]

theorem central (hm : 0 < m) (hn : 0 < n) :
    rest m z * n ∣ k ↔ n ∣ k ∧ (↑(m*n):ℤ) ∣ z*k := by
  constructor
  · intro h
    refine ⟨(dvd_mul_left _ _).trans h,?_⟩
    obtain ⟨v,rfl⟩ := h
    have hh := mul_dvd_mul ((rest_iff hm).mp (dvd_refl (rest m z))) (dvd_refl (n:ℤ))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    convert! dvd_mul_of_dvd_left hh (v:ℤ) using 1
    ring
  rintro ⟨⟨v,rfl⟩,h⟩
  rw [Nat.mul_comm n v]
  apply Nat.mul_dvd_mul _ (dvd_refl n)
  apply (rest_iff hm).mpr
  apply (mul_dvd_mul_iff_right (show (n:ℤ) ≠ 0 by positivity)).mp
  rw [Nat.cast_mul,Nat.cast_mul] at h
  convert! h using 1
  ring

theorem primitive {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ (a b : ℤ) (k : ℕ), IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ 0 < k ∧
      u = a*k ∧ v = b*k := by
  let k := Nat.gcd u.natAbs v.natAbs
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu)
  have hl : (k:ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hr : (k:ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  refine ⟨u/k,v/k,k,?_,?_,?_,hk, (Int.ediv_mul_cancel hl).symm, (Int.ediv_mul_cancel hr).symm⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_ediv_of_dvd hl,Int.natAbs_ediv_of_dvd hr,
      Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hk
  · intro h
    exact hu (by simpa [h] using (Int.ediv_mul_cancel hl).symm)
  intro h
  exact hv (by simpa [h] using (Int.ediv_mul_cancel hr).symm)

theorem common {w : ℤ} (hc : IsCoprime z w) (hz : (n:ℤ) ∣ z*k) (hw : (n:ℤ) ∣ w*k) : n ∣ k := by
  obtain ⟨a,b,h⟩ := hc
  rw [← Int.natCast_dvd_natCast,← one_mul (k:ℤ),← h,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hw _)

end BoxMoments.Periods
