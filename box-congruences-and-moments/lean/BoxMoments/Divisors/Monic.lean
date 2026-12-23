module

public import BoxMoments.Divisors.Global

/-!
# Monic equations for a quotient

A divisibility in the normalization produces an equation in the original
ring. Its coefficients can then be evaluated even at points where there
is no chosen lift to the normalization.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Divisors

variable {R S : Type*} [CommRing R] [CommRing S] {z t : R} {a : ℕ → R} {n : ℕ}

def Equation (z t : R) (n : ℕ) (a : ℕ → R) : Prop :=
  z^n = ∑ i ∈ range n, a i * z^i * t^(n-i)

theorem Equation.map (h : Equation z t n a) (f : R →+* S) :
    Equation (f z) (f t) n (fun i => f (a i)) := by
  unfold Equation
  simpa only [_root_.map_pow,_root_.map_mul,map_sum] using congrArg f
    (show z^n = _ from h)

theorem integral_division [Algebra R S] [Nontrivial S] (hi : Function.Injective (algebraMap R S))
    (hw' : ∀ w : S, IsIntegral R w) (h : algebraMap R S t ∣ algebraMap R S z) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → R, Equation z t n a := by
  let f := algebraMap R S
  obtain ⟨w,hw⟩ := h
  obtain ⟨P,hP,he⟩ := hw' w
  have hn : 0 < P.natDegree := hP.natDegree_pos.mpr (by rintro rfl; simp at he)
  rw [eval₂_eq_sum_range,sum_range_succ,hP.coeff_natDegree,map_one,one_mul] at he
  refine ⟨P.natDegree,hn,fun i => -P.coeff i,?_⟩
  unfold Equation
  apply hi
  simp only [_root_.map_pow,_root_.map_mul,map_sum,map_neg,hw,mul_pow]
  have he' : w ^ P.natDegree = -(∑ i ∈ range P.natDegree, f (P.coeff i) * w ^ i) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  rw [he']
  rw [mul_neg,mul_sum,← sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : f t ^ P.natDegree = f t ^ i * f t ^ (P.natDegree-i) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  change -(f t ^ P.natDegree * (f (P.coeff i) * w ^ i)) = -f (P.coeff i) * (f t ^ i * w ^ i) * f t ^ (P.natDegree-i)
  rw [hp]
  ring

theorem monic_division [IsDomain R] (h : algebraMap R (Normal R) t ∣ algebraMap R (Normal R) z) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → R, Equation z t n a :=
  integral_division (into_normal R) (fun w => integralClosure.isIntegral w) h

theorem Equation.ratio {w y : ℚ} {A : ℕ → ℚ} (h : Equation w y n A) (hy : y ≠ 0) :
    (w/y)^n = ∑ i ∈ range n, A i * (w/y)^i := by
  rw [div_pow,div_eq_iff (pow_ne_zero _ hy),sum_mul]
  refine h.trans (sum_congr rfl fun i hi => ?_)
  rw [div_pow,show y^n = y^i*y^(n-i) by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le],
    ← mul_assoc,mul_assoc (A i) _ (y^i),div_mul_cancel₀ _ (pow_ne_zero _ hy)]

end BoxMoments.Divisors
