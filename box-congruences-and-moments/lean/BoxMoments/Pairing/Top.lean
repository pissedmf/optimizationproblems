module

public import BoxMoments.Pairing.Extraction

/-!
# Top coefficient and its exact divisibility
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Pairing

open Patch

variable {q h H K D A : ℕ} {c d : ZMod q} {e : ℤ × ℤ} {P Q : ℤ[X]}

theorem centred_degree (P : ℤ[X]) : (centred P).natDegree = P.natDegree := natDegree_sub_C

theorem centred_leading (h : 0 < (centred P).natDegree) :
    (centred P).leadingCoeff = P.leadingCoeff := by
  rw [centred_degree] at h
  rw [leadingCoeff,centred_degree,centred,coeff_sub,coeff_C,ite_eq_right h.ne',sub_zero]
  rfl

theorem top_identity {u : ZMod q} (hm : 0 < P.natDegree) (hn : 0 < Q.natDegree)
    (hi : identityMod q (curve c d u) P Q) :
    (q : ℤ) ∣ (u.val : ℤ) * (P.leadingCoeff * Q.leadingCoeff) := by
  have h := identity_iff.mp hi (P.natDegree + Q.natDegree)
  have he (a : ℤ) : (a : ℤ[X]) = C a := by simp
  simp only [curve,map_sub,map_add,map_mul,substitute_C,substitute_first,substitute_second,
    he,coeff_sub,coeff_add,coeff_C_mul,coeff_mul_degree_add_degree,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + Q.natDegree by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < P.natDegree + Q.natDegree by omega),
    mul_zero,add_zero,zero_sub,dvd_neg] at h
  exact h

def part (q : ℕ) (u : ℤ) := Nat.gcd q u.natAbs

theorem part_dvd (q : ℕ) (u : ℤ) : part q u ∣ q := Nat.gcd_dvd_left _ _
theorem part_dvd_abs (q : ℕ) (u : ℤ) : part q u ∣ u.natAbs := Nat.gcd_dvd_right _ _

theorem gcd_lift {n m k : ℕ} (h : n ∣ m*k) : n ∣ n.gcd m * k := by
  have hh := Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_refl n) k) h
  rwa [Nat.gcd_mul_right] at hh

theorem gcd_three {n m x y : ℕ} (h : n ∣ m*(x*y)) :
    n ∣ n.gcd m * (n.gcd x * n.gcd y) := by
  have h₁ := gcd_lift h
  rw [mul_left_comm] at h₁
  have h₂ := gcd_lift h₁
  rw [← mul_assoc,mul_comm] at h₂
  exact (gcd_lift h₂).trans (by apply dvd_of_eq; ring)

namespace Witness

variable (W : Witness c d H K h D A e)

def m := (centred W.P).natDegree
def n := (centred W.Q).natDegree
def u := (centred W.P).leadingCoeff
def v := (centred W.Q).leadingCoeff

theorem degrees : 0 < W.m ∧ W.m ≤ D ∧ 0 < W.n ∧ W.n ≤ D :=
  ⟨W.varies.1,W.first.degree,W.varies.2,W.second.degree⟩

theorem sizes : W.u.natAbs ≤ A*H ∧ W.v.natAbs ≤ A*K :=
  ⟨W.first.coeff _,W.second.coeff _⟩

theorem nonzero : W.u ≠ 0 ∧ W.v ≠ 0 :=
  ⟨leadingCoeff_ne_zero.mpr (by have := W.varies.1; intro he; simp [he] at this),
   leadingCoeff_ne_zero.mpr (by have := W.varies.2; intro he; simp [he] at this)⟩

theorem classes (hh : h ∣ q) : h ∣ part q W.u ∧ h ∣ part q W.v :=
  ⟨Nat.dvd_gcd hh (Int.natCast_dvd.mp (W.left _)),
    Nat.dvd_gcd hh (Int.natCast_dvd.mp (W.right _))⟩

theorem top : q ∣ depth (phase c d e) * (part q W.u * part q W.v) := by
  have hm := W.varies.1
  have hn := W.varies.2
  rw [centred_degree] at hm hn
  have hu := Int.natCast_dvd.mp (top_identity hm hn W.main)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at hu
  rw [u,v,centred_leading W.varies.1,centred_leading W.varies.2]
  exact gcd_three hu

end Witness

end BoxMoments.Pairing
