module

public import BoxMoments.Triples.Exchange

/-!
# A single reading over all primes

Multiplying the four loss factors avoids logarithms and handles the
rounding of each exponent before taking the fourth root.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

abbrev Table := ℕ → Index → ℕ

def paid (P : Finset ℕ) (b : Table) := ∏ p ∈ P, p ^ fee (b p)

open Classical in
def charge (P : Finset ℕ) (b : Table) : ℝ :=
  if Avoidable P b then 1 else √(√(paid P b : ℝ))

def price (P : Finset ℕ) (b : Table) (t : ℕ → Reading → ℕ) (r : Reading) :=
  ∏ p ∈ P, p^deficit (b p) (t p r)

variable {P : Finset ℕ} {b : Table} {t : ℕ → Reading → ℕ}

theorem dyadic (P : Finset ℕ) : ∏ p ∈ P, p ^ extra p ≤ 2 := by
  by_cases h : 2 ∈ P
  · rw [prod_eq_single_of_mem 2 h (fun p _ hp => by simp [extra,hp])]
    decide
  · rw [prod_eq_one fun p hp => by simp [extra,show p ≠ 2 from fun he => h (he ▸ hp)]]
    decide

theorem paid_pos (hp : ∀ p ∈ P, Nat.Prime p) (b : Table) : 0 < paid P b :=
  prod_pos fun p h => pow_pos (hp p h).pos _

theorem charge_one (hp : ∀ p ∈ P, Nat.Prime p) (b : Table) : 1 ≤ charge P b := by
  rw [charge]
  split
  · exact le_rfl
  · rw [Real.one_le_sqrt,Real.one_le_sqrt]
    exact Nat.one_le_cast.mpr (paid_pos hp b)

theorem charge_eq_one (h : Avoidable P b) : charge P b = 1 := by
  classical
  rw [charge,ite_eq_left h]

theorem fourth (x : ℝ) (hx : 0 ≤ x) : (√(√x))^4 = x := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

theorem charge_four (hp : ∀ p ∈ P, Nat.Prime p) (b : Table) :
    charge P b ^ 4 ≤ (paid P b : ℝ) := by
  rw [charge]
  split
  · rw [one_pow]
    exact Nat.one_le_cast.mpr (paid_pos hp b)
  · exact (fourth _ (Nat.cast_nonneg _)).le

theorem price_product (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, Separated (b p) (t p) (extra p)) :
    ∏ r, price P b t r ≤ 2^4 * paid P b := by
  unfold price
  rw [prod_comm]
  have hh (p : ℕ) (hm : p ∈ P) :
      (∏ r, p ^ deficit (b p) (t p r)) ≤ (p^extra p)^4 * p^fee (b p) := by
    rw [prod_pow_eq_pow_sum,← pow_mul,← pow_add,mul_comm (extra p),add_comm]
    exact Nat.pow_le_pow_right (hp p hm).pos (sum_fee (h p hm))
  refine (prod_le_prod hh).trans ?_
  rw [prod_mul_distrib,prod_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dyadic P) 4)

theorem price_choice (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, Separated (b p) (t p) (extra p)) :
    ∃ r, (price P b t r : ℝ) ≤ 2 * charge P b := by
  by_cases ha : Avoidable P b
  · obtain ⟨r,hr⟩ := avoid h ha
    have he : price P b t r ≤ 2 :=
      (prod_le_prod fun p hm => Nat.pow_le_pow_right (hp p hm).pos (hr p hm)).trans (dyadic P)
    rw [charge_eq_one ha,mul_one]
    exact ⟨r,by exact_mod_cast he⟩
  · have hc := zero_lt_one.trans_le (charge_one hp b)
    by_contra! hn
    have hm := prod_lt_prod_of_nonempty₀ (s := univ)
      (fun _ _ => by positivity : ∀ _ : Reading, _ ∈ univ → 0 < 2 * charge P b)
      (fun r _ => hn r) univ_nonempty
    rw [prod_const,card_univ,Fintype.card_fin,mul_pow,charge,ite_eq_right ha,
      fourth _ (Nat.cast_nonneg _),← Nat.cast_prod] at hm
    exact (not_lt_of_ge (price_product hp h)) (by exact_mod_cast hm)

end BoxMoments.Triples
