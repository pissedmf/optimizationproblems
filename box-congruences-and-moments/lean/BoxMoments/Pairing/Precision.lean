module

public import BoxMoments.Pairing.Top

/-!
# Integer forms of the two precision budgets

The excess is the integer aXY/q, where a denotes the gcd of the target
with q and X,Y the two parts of the leading coefficients. Working with
this integer retains all the negative terms of the logarithmic comparison.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing

def excess (q a X Y : ℕ) := a * (X*Y) / q

/-- The modulus of the congruence on the reduced leading coefficients. -/
def precision (q a b X Y C : ℕ) := b / Nat.gcd b (a * (excess q a X Y * C))

/-- Growth of the input modulus after allowing all fixed exceptional digits. -/
def gain (q X Y C : ℕ) := q / Nat.gcd q (X*Y*C)

variable {q a b h X Y C : ℕ}

theorem excess_eq (ht : q ∣ a * (X*Y)) : q * excess q a X Y = a * (X*Y) :=
  Nat.mul_div_cancel' ht

theorem precision_dvd (q a b X Y C : ℕ) : precision q a b X Y C ∣ b :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem precision_pos (hb : 0 < b) : 0 < precision q a b X Y C :=
  Nat.pos_of_dvd_of_pos (precision_dvd _ _ _ _ _ _) hb

theorem gain_pos (hq : 0 < q) : 0 < gain q X Y C :=
  Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hq

theorem gain_dvd (hh : h ∣ q) (hx : h ∣ X) : h * gain q X Y C ∣ q := by
  have hd := Nat.dvd_gcd hh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx Y) C)
  have he := Nat.mul_dvd_mul_right hd (gain q X Y C)
  rwa [gain,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at he

theorem gain_lower (hx : 0 < X) (hy : 0 < Y) (hc : 0 < C) :
    q ≤ X*Y*C * gain q X Y C := by
  have he := Nat.gcd_dvd_right q (X*Y*C)
  have hd := Nat.le_of_dvd (by positivity : 0 < X*Y*C) he
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left q (X*Y*C))).symm.le.trans
    (Nat.mul_le_mul_right _ hd)

theorem precision_lower (hq : 0 < q) (ha : 0 < a) (hx : 0 < X) (hy : 0 < Y) (hc : 0 < C)
    (ht : q ∣ a * (X*Y)) (ho : a ≤ b) (hg : Nat.gcd a b ∣ 2) :
    q ≤ 2*C * precision q a b X Y C * (X*Y) := by
  let δ := excess q a X Y
  have he : q*δ = a*(X*Y) := excess_eq ht
  have hd : 0 < δ := Nat.div_pos (Nat.le_of_dvd (by positivity) ht) hq
  have hk : Nat.gcd b (a * (δ*C)) ∣ 2 * (δ*C) := by
    have h1 := Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b (a*(δ*C))) (δ*C))
      (Nat.gcd_dvd_right b (a*(δ*C)))
    rw [Nat.gcd_mul_right, Nat.gcd_comm b a] at h1
    exact h1.trans (Nat.mul_dvd_mul_right hg _)
  have hh : b ≤ 2 * (δ*C) * precision q a b X Y C :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left b (a*(δ*C)))).symm.le.trans
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) hk))
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ ≤ 2 * (δ*C) * precision q a b X Y C * q := Nat.mul_le_mul_right q (ho.trans hh)
    _ = 2*C * precision q a b X Y C * (q*δ) := by ring
    _ = _ := by rw [he]; ring

theorem precision_le (hb : b ∣ q) (hq : 0 < q) : precision q a b X Y C ≤ q :=
  Nat.le_of_dvd hq ((precision_dvd _ _ _ _ _ _).trans hb)

end BoxMoments.Pairing
