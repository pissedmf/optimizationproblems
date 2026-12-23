module

public import BoxMoments.Rees.Extract

/-!
# Clearing the equation over the original ring

Degree (N−j)(1,1,w) supplies (IJL^w)^(N−j). Multiplication
of the root by D puts D^(N−j) on the jth coefficient, so a
single denominator that works linearly suffices in every degree.
-/

@[expose] public section

noncomputable section

open AddMonoidAlgebra Finset

namespace BoxMoments.Rees.Filtration

open Pairing.Local.Ratio

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {B : Filtration R} {N w : ℕ} {z : R}

theorem descend (hi : Function.Injective (algebraMap R K)) (hN : 0 < N)
    {β : ℕ → K} (ha : ∀ j < N, B.Allowed ((N-j) • weight w) (β j))
    (he : algebraMap R K z ^ N = ∑ j ∈ range N, β j * algebraMap R K z ^ j) :
    ∃ n e : ℕ, 0 < n ∧ IntegralOver (B.I*B.J*B.L^w) (B.den n e*z) := by
  classical
  obtain ⟨n,e,hn,hc⟩ := clear_all (d := fun j => (N-j) • weight w) (range N)
    (fun j hj => ha j (mem_range.mp hj))
  have hd (j : ℕ) (hj : j < N) :
      ∃ x ∈ (B.I*B.J*B.L^w)^(N-j), algebraMap R K (B.den n e)^(N-j) * β j = algebraMap R K x := by
    rw [← level_weight]
    exact clear_power (Nat.sub_pos_of_lt hj) (hc j (mem_range.mpr hj))
  choose! a hm hg using hd
  refine ⟨n,e,hn,N,hN,a,hm,hi ?_⟩
  rw [map_pow,map_mul,mul_pow,he,mul_sum,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hp : algebraMap R K (B.den n e)^N =
      algebraMap R K (B.den n e)^(N-j) * algebraMap R K (B.den n e)^j := by
    rw [← pow_add,Nat.sub_add_cancel hj'.le]
  rw [hp,map_mul,map_pow,map_mul,← hg j hj',mul_pow]
  ring

theorem recover (hi : Function.Injective (algebraMap R K)) (hN : 0 < N)
    {a : ℕ → Laurent K} (ha : ∀ i, B.Good (a i))
    (h : Divisors.Equation (tag K (w • third) * embed R K z)
      (tag K (-first) * tag K (-second)) N a) :
    ∃ n e : ℕ, 0 < n ∧ IntegralOver (B.I*B.J*B.L^w) (B.den n e*z) := by
  have ht : tag K (-first) * tag K (-second) * tag K (first+second) = 1 := by
    rw [tag_mul,← neg_add,tag_inverse]
  have hw : w • third + (first+second) = weight w := by
    ext <;> simp [first,second,third,weight]
  have hh := cancel_tag h ht
  rw [mul_right_comm _ (embed R K z),tag_mul,hw,tagged] at hh
  obtain ⟨β,hβ,he⟩ := extract ha hh
  exact descend hi hN hβ he

end BoxMoments.Rees.Filtration
