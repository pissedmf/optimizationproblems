module

public import BoxMoments.Expansion.Gain

/-!
# A common denominator for one row of the square system
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Expansion

open Systems Scaling

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] {Λ : Finset (ι → ℕ)}

def row (z : R) (c : Entries Λ → R) (j : Λ) (x : ι → R) :=
  ∑ e : Λ, c (j,e) * monomials Λ x e * z^(Cluster.degree Λ - ∑ i, e.val i)

theorem map_row (f : R →+* S) (z : R) (c : Entries Λ → R) (j : Λ) (x : ι → R) :
    f (row z c j x) = row (f z) (f ∘ c) j (f ∘ x) := by
  simp [row,monomials,map_sum,map_prod]

theorem scalar_monomial (s : R) (x : ι → R) (e : Λ) :
    monomials Λ (fun i => s*x i) e = s^(∑ i, e.val i) * monomials Λ x e := by
  simp only [monomials,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem cancel_power {z s : R} (h : z*s = 1) {d n : ℕ} (hd : n ≤ d) :
    s^(d+1) * z^(d-n) = s * s^n := by
  rw [pow_succ',mul_assoc]
  conv_lhs => arg 2; arg 1; rw [← Nat.add_sub_of_le hd,pow_add]
  rw [mul_assoc,← mul_pow,mul_comm s z,h,one_pow,mul_one]

theorem row_normalize {z s : R} (h : z*s = 1) (c : Entries Λ → R) (j : Λ) (x : ι → R) :
    s^(Cluster.degree Λ+1) * row z c j x =
      Cluster.value (fun l => s*c l) j (fun i => s*x i) := by
  rw [row,Cluster.value,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [scalar_monomial,show ∀ a b c d : R, a*(b*c*d) = (a*d)*b*c
    from fun _ _ _ _ => by ring,cancel_power h
      (show (∑ i, e.val i) ≤ Cluster.degree Λ from le_sup e.property)]
  ring

theorem row_high {U : Witness.Orders R} {z : R} {c : Entries Λ → R} {x : ι → R}
    {u : ι → ℝ} (hz : U.high z 0) (hc : ∀ l, U.high (c l) 0) (hx : ∀ i, U.high (x i) (-(u i)))
    (hu : ∀ e : Λ, Cluster.weight e.val u ≤ 1) (j : Λ) : U.high (row z c j x) (-1) := by
  refine U.sum fun e _ => ?_
  have ht := U.prod (I := univ) fun i _ => U.pow (e.val i) (hx i)
  simp only [mul_neg,sum_neg_distrib] at ht
  refine U.lower (U.mul (U.mul (hc (j,e)) ht) (U.pow _ hz)) ?_
  simpa only [mul_zero,add_zero,zero_add,neg_le_neg_iff,Cluster.weight] using hu e

open Polynomial

variable {L : Type*} [Field L] {w : PowerSeries L} {t z : L}

theorem interpret_row (hw : shift z X * w = 1) (ht : t ≠ 0) (a : ℕ)
    (c : Entries Λ → L[X]) (j : Λ) (x : ι → L[X]) :
    interpret w z t (a*(Cluster.degree Λ+1)) (row (X^a) c j x) =
      Cluster.value (interpret w z t a ∘ c) j (interpret w z t a ∘ x) := by
  rw [interpret_eq,pow_mul,map_row,map_row,map_pow,map_pow]
  rw [row_normalize (by rw [← mul_pow,interpret_parameter hw ht,one_pow])]
  simp only [Function.comp_def,interpret_eq]

end BoxMoments.Expansion
