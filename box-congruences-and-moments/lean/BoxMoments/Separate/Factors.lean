module

public import BoxMoments.Separate.Gauss
public import BoxMoments.Local.Factors

/-!
# Costs of a centred patch at one prime

Write the relation as AU + BV + TUV = 0 modulo p^a. Instead
of dividing the factors by their constants, retain both constant
valuations in the Gauss norm. This treats ties and unequal orders
in a single estimate.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Separate

open Pairing Pairing.Local

variable {p a s u v m n f g : ℕ} [Fact p.Prime] {A B T : ℤ} {P Q : ℤ[X]}

def share (m n : ℕ) : ℝ := m / ((m:ℝ) + n)

theorem share_sum (hm : 0 < m) (n : ℕ) : share m n + share n m = 1 := by
  rw [share,share,add_comm (n:ℝ),← add_div,div_self (by positivity)]

def Clears (p a : ℕ) (A B T : ℤ) (P Q : ℤ[X]) :=
  ∀ i, (p:ℤ)^a ∣ (C A * centred P + C B * centred Q + C T * (centred P * centred Q)).coeff i

omit [Fact p.Prime] in
theorem Clears.swap (h : Clears p a A B T P Q) : Clears p a B A T Q P := by
  unfold Clears
  rw [add_comm (C B * centred Q),mul_comm (centred Q)]
  exact h

omit [Fact p.Prime] in
theorem Clears.high (h : Clears p a A B T P Q) (ht : (p:ℤ)^s ∣ T) :
    High p (a+s) ((C B + C T * centred P)*(C A + C T * centred Q)) := by
  intro i hi
  have he : (C B + C T * centred P)*(C A + C T * centred Q) =
      C (B*A) + C T * (C A * centred P + C B * centred Q + C T * (centred P * centred Q)) := by
    rw [map_mul]; ring
  rw [he,coeff_add,coeff_C,ite_eq_right hi.ne',zero_add,coeff_C_mul,add_comm a,pow_add]
  exact mul_dvd_mul ht (h i)

theorem Clears.bound (h : Clears p a A B T P Q)
    (ha : Exact p u A) (hb : Exact p v B) (ht : Exact p s T)
    (hk : u+v ≤ a+s) (hm : 0 < (centred P).natDegree) (hf : Exact p f (centred P).leadingCoeff) :
    (v:ℝ) + ((a:ℝ)+s-(u+v)) * share (centred P).natDegree (centred Q).natDegree ≤ s+f := by
  let m := (centred P).natDegree
  let n := (centred Q).natDegree
  let r := ((a:ℝ)+s-(u+v)) / ((m:ℝ)+n)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by positivity)
  have hm' : 0 < m := hm
  have hs : r*((m:ℝ)+n) = (a:ℝ)+s-(u+v) := div_mul_cancel₀ _ (by positivity)
  have hg := leading (F := C B + C T * centred P) (G := C A + C T * centred Q)
    (u := v) (v := u) (f := s+f) (by rwa [factor_zero]) (by rwa [factor_zero]) (h.high ht.1) hr
    (by rw [factor_degree _ ht.ne_zero,factor_degree _ ht.ne_zero,hs,Nat.cast_add]; linarith)
    (by rw [factor_lead _ ht.ne_zero hm]; exact (exact_mul Fact.out ht hf).1)
  rw [factor_degree _ ht.ne_zero,Nat.cast_add] at hg
  unfold share
  rwa [← mul_div_assoc,← div_mul_eq_mul_div]

end BoxMoments.Separate
