module

public import BoxMoments.Ratio.Universal

/-!
# The recurrence when one factor is linear

In the ideal of nonconstant coefficients of FG, if F = a + bT,
the coefficient of degree n of G satisfies aⁿ gₙ = (−b)ⁿ g₀.
This gives a linear polynomial in the leading quotient for every n.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Pairing.Local.Ratio

variable {R : Type*} [CommRing R] {I : Ideal R} {x : R}

theorem IntegralOver.of_mem (hx : x ∈ I) : IntegralOver I x := by
  refine ⟨1,by decide,fun _ => x,?_,?_⟩
  · intro j hj
    rw [show j = 0 by omega,Nat.sub_zero,pow_one]
    exact hx
  · simp

theorem change_mem (F : R[X]) (n : ℕ) : F.coeff (n+1) ∈ changes F :=
  Ideal.subset_span (Set.mem_range_self n)

def Linear (F : R[X]) := F = C (F.coeff 0) + C (F.coeff 1) * X

theorem generic_linear (b : Bool) : Linear (genericPoly b 1) := by
  have hu : genericPoly b 1 = C (MvPolynomial.X (b,0)) + C (MvPolynomial.X (b,1)) * X := by
    simp [genericPoly,sum_range_succ]
  rw [Linear,hu]
  simp

theorem recurrence {F : R[X]} (hf : Linear F) (G : R[X]) (n : ℕ) :
    (F*G).coeff (n+1) = F.coeff 0 * G.coeff (n+1) + F.coeff 1 * G.coeff n := by
  conv_lhs => rw [hf,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul]

theorem linear_relation {F : R[X]} (hf : Linear F) (G : R[X]) (n : ℕ) :
    (F.coeff 0)^n * G.coeff n - (-(F.coeff 1))^n * G.coeff 0 ∈ changes (F*G) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (changes (F*G)).sub_mem
      ((changes (F*G)).mul_mem_left (F.coeff 0^n) (change_mem (F*G) n))
      ((changes (F*G)).mul_mem_left (F.coeff 1) ih)
    rw [recurrence hf] at h
    exact (show (F.coeff 0)^n * (F.coeff 0 * G.coeff (n+1) + F.coeff 1 * G.coeff n) -
      F.coeff 1 * (F.coeff 0^n * G.coeff n - (-(F.coeff 1))^n * G.coeff 0) =
      (F.coeff 0)^(n+1) * G.coeff (n+1) - (-(F.coeff 1))^(n+1) * G.coeff 0 by ring) ▸ h

def line (n : ℕ) : ℤ[X] := X - C ((-1 : ℤ)^n)

theorem line_degree (n : ℕ) : (line n).natDegree = 1 := natDegree_X_sub_C _

theorem line_constant (n : ℕ) : (line n).coeff 0 ≠ 0 := by
  rw [line,coeff_sub,coeff_X,coeff_C]
  simp

theorem line_bezout (n : ℕ) : Bezout (line n) 1 := by
  exact ⟨0,1,by simp [line]⟩

theorem line_hom (n : ℕ) (x y : R) : hom (line n) x y = x - (-1 : R)^n*y := by
  rw [hom,line_degree,sum_range_succ,sum_range_one]
  simp only [line,coeff_sub,coeff_X,coeff_C]
  simp
  ring

theorem left_relation {F : R[X]} (hf : Linear F) (G : R[X]) (n : ℕ) :
    hom (line n) (topPair 1 n n 1 F G).1 (topPair 1 n n 1 F G).2 ∈ changes (F*G) := by
  have hu := (changes (F*G)).mul_mem_left (-((-1 : R)^n)) (linear_relation hf G n)
  have hs : ((-1 : R)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  rw [line_hom]
  simp only [topPair,pow_one]
  refine (show -((-1 : R)^n) * (F.coeff 0^n * G.coeff n - (-F.coeff 1)^n * G.coeff 0) =
    F.coeff 1^n * G.coeff 0 - (-1)^n*(G.coeff n * F.coeff 0^n) from ?_) ▸ hu
  rw [neg_pow]
  linear_combination F.coeff 1^n * G.coeff 0 * hs

theorem right_relation (F : R[X]) {G : R[X]} (hg : Linear G) (m : ℕ) :
    hom (line m) (topPair m 1 1 m F G).1 (topPair m 1 1 m F G).2 ∈ changes (F*G) := by
  have hu := linear_relation hg F m
  rw [mul_comm G F,neg_pow] at hu
  rw [line_hom]
  simp only [topPair,pow_one]
  convert hu using 1
  ring

end BoxMoments.Pairing.Local.Ratio
