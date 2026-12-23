module

public import BoxMoments.Local.Identity

/-!
# The integer-polynomial input from Lemma 10.3

Dividing by the two unit constant coefficients gives the normalization
of the paper. The relation below uses cross multiplication so that
no choice of inverses, lifts or logarithms enters the statement.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local

/-- Every positive-degree coefficient is divisible by p^i. -/
def High (p i : ℕ) (P : ℤ[X]) := ∀ j, 0 < j → (p : ℤ)^i ∣ P.coeff j

structure Conditions (p m n f g i j : ℕ) (F G : ℤ[X]) : Prop where
  first : F.natDegree = m
  second : G.natDegree = n
  unitF : Regular p (F.coeff 0)
  unitG : Regular p (G.coeff 0)
  leadF : Exact p f F.leadingCoeff
  leadG : Exact p g G.leadingCoeff
  highF : High p i F
  highG : High p i G
  highFG : High p j (F*G)

def Same (N : ℕ) (z w : ℤ × ℤ) :=
  ((z.1*w.2 : ℤ) : ZMod N) = ((w.1*z.2 : ℤ) : ZMod N)

def leading (p f g b c : ℕ) (F G : ℤ[X]) : ℤ × ℤ :=
  ((strip p f F.leadingCoeff)^b * (G.coeff 0)^c,
    (strip p g G.leadingCoeff)^c * (F.coeff 0)^b)

/-- Uniform leading-ratio bound for integer polynomials. The two extra
indices i and j are lower bounds, so the hypothesis on precision is
stronger than the one using the actual minima. -/
def LeadingBound : Prop :=
  ∀ D : ℕ, ∃ B C : ℕ, 0 < B ∧ 0 < C ∧
    ∀ p m n f g i j k : ℕ, p.Prime → 0 < m → 0 < n → m ≤ D → n ≤ D →
    0 < k → k + f + g + ord p C ≤ i+j →
    ∃ l : ℤ[X] → ℤ[X] → Fin B,
      ∀ F G F' G' : ℤ[X], Conditions p m n f g i j F G → Conditions p m n f g i j F' G' →
      l F G = l F' G' →
      Same (p^k) (leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F G)
        (leading p f g (n / Nat.gcd n m) (m / Nat.gcd n m) F' G')

variable {p s i j : ℕ} {x y : ℤ} {P Q : ℤ[X]}

theorem Exact.ne_zero (h : Exact p s x) : x ≠ 0 :=
  fun he => h.2 (he.symm ▸ dvd_zero _)

theorem factor_degree (x : ℤ) (hy : y ≠ 0) (P : ℤ[X]) :
    (C x + C y * centred P).natDegree = (centred P).natDegree := by
  rw [natDegree_C_add,natDegree_C_mul hy]

theorem factor_zero (x y : ℤ) (P : ℤ[X]) :
    (C x + C y * centred P).coeff 0 = x := by
  simp [centred,coeff_zero_eq_eval_zero]

theorem factor_lead (x : ℤ) (hy : y ≠ 0) (h : 0 < (centred P).natDegree) :
    (C x + C y * centred P).leadingCoeff = y * (centred P).leadingCoeff := by
  rw [leadingCoeff,factor_degree x hy,coeff_add,coeff_C,ite_eq_right h.ne',zero_add,coeff_C_mul]
  rfl

theorem factor_high (x : ℤ) (hy : Exact p s y)
    (h : ∀ j, (p : ℤ)^i ∣ (centred P).coeff j) :
    High p (s+i) (C x + C y * centred P) := by
  intro j hj
  rw [coeff_add,coeff_C,ite_eq_right hj.ne',zero_add,coeff_C_mul,pow_add]
  exact mul_dvd_mul hy.1 (h j)

end BoxMoments.Pairing.Local
