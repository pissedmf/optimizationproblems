module

public import BoxMoments.Factors.Order

/-!
# The poles of a polynomial with variable coefficients

The leading coefficient contributes nothing. Lower coefficients are
charged only at their poles, with multiplicity.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

def loss (Q : Polynomial F) := ∑ l ∈ range Q.natDegree, (-P.ord (Q.coeff l)).toNat

theorem coeff_ge {Q : Polynomial F} (hQ : Q.Monic) {l : ℕ} (hl : l ≤ Q.natDegree) :
    -(P.loss Q:ℤ) ≤ P.ord (Q.coeff l) := by
  rcases hl.eq_or_lt with rfl|hl
  · rw [hQ.coeff_natDegree,P.one]; omega
  have ht : (-P.ord (Q.coeff l)).toNat ≤ P.loss Q :=
    single_le_sum (f := fun i => (-P.ord (Q.coeff i)).toNat)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
  omega

theorem power_ge {x : F} {b l d : ℕ} (h : -(b:ℤ) ≤ P.ord x)
    (hl : l ≤ d) (hx : x^l ≠ 0) :
    -(d:ℤ) * b ≤ P.ord (x^l) := by
  have ht : P.ord (x^l) = (l:ℤ) * P.ord x := by
    by_cases h0 : x = 0
    · have he : l = 0 := by
        by_contra hn
        apply hx
        rw [h0,zero_pow hn]
      rw [he,pow_zero,P.one,Nat.cast_zero,zero_mul]
    exact P.pow h0 l
  rw [ht]
  have hi : (l:ℤ) ≤ d := by exact_mod_cast hl
  nlinarith

theorem eval_ge {Q : Polynomial F} (hQ : Q.Monic) {x : F} {b : ℕ}
    (h : -(b:ℤ) ≤ P.ord x) (hx : Q.eval x ≠ 0) :
    -(Q.natDegree:ℤ) * b - P.loss Q ≤ P.ord (Q.eval x) := by
  rw [← P.order_mem hx,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self Q.natDegree)]
  apply Submodule.sum_mem
  intro l hl
  have hi := Nat.le_of_lt_succ (mem_range.mp hl)
  by_cases ht : Q.coeff l * x^l = 0
  · rw [ht]; exact Submodule.zero_mem _
  have ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  rw [P.order_mem ht,P.mul ha hb]
  linarith only [P.coeff_ge hQ hi,P.power_ge h hi hb]

end BoxMoments.Poles.Place
