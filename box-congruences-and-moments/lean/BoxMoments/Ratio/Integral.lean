module

public import BoxMoments.Ratio.Uniform

/-!
# A monic equation over powers of an ideal

The coefficient of degree j in a monic equation of degree n lies in
I^(n-j). On specializing to integers this gives the same divisibility
at every prime as membership in I.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing.Local.Ratio

variable {R : Type*} [CommRing R] {I J : Ideal R} {z : R} {p k i : ℕ} {x : ℤ}

def IntegralOver (I : Ideal R) (z : R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → R,
    (∀ j < n, a j ∈ I^(n-j)) ∧ z^n = ∑ j ∈ range n, a j * z^j

theorem ideal_pow_mono (h : I ≤ J) (n : ℕ) : I^n ≤ J^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h

theorem exact_pow (hp : p.Prime) (hx : Exact p i x) (n : ℕ) : Exact p (i*n) (x^n) := by
  induction n with
  | zero =>
    have h1 := exact_ord hp (show 0 < 1 by decide)
    simpa [ord] using h1
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (exact_mul hp ih hx).1

theorem strict_term {n j : ℕ} (hj : j < n) (hi : i < k) :
    i*n+1 ≤ k*(n-j)+i*j := by
  calc
    _ ≤ (i+1)*(n-j)+i*j := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_left i hj.le
      omega
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _

theorem IntegralOver.dvd (h : IntegralOver I z) (hp : p.Prime) (φ : R →+* ℤ)
    (he : Ideal.map φ I ≤ Ideal.span {(p : ℤ)^k}) : (p : ℤ)^k ∣ φ z := by
  by_cases hz : φ z = 0
  · rw [hz]; exact dvd_zero _
  let i := ord p (φ z).natAbs
  have hi : Exact p i (φ z) := exact_val hp hz
  by_contra hh
  have hk : i < k := lt_of_not_ge fun hle => hh ((pow_dvd_pow _ hle).trans hi.1)
  obtain ⟨n,_,a,ha,heq⟩ := h
  have hc (j : ℕ) (hj : j < n) : (p : ℤ)^(k*(n-j)) ∣ φ (a j) := by
    have hm := Ideal.mem_map_of_mem φ (ha _ hj)
    rw [Ideal.map_pow] at hm
    have hf := ideal_pow_mono he (n-j) hm
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← pow_mul] at hf
  apply (exact_pow hp hi n).2
  rw [← map_pow,heq,map_sum]
  apply Finset.dvd_sum
  intro j hj
  rw [map_mul,map_pow]
  have hlt := mem_range.mp hj
  refine (pow_dvd_pow _ (strict_term hlt hk)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (hc _ hlt) (exact_pow hp hi _).1

end BoxMoments.Pairing.Local.Ratio
