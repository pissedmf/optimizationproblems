module

public import BoxMoments.Geometry.Choice
public import BoxMoments.Modulus.Leading

/-!
# Partial coefficients as the tests defining the finite open
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Geometry

open Support Modulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear form for G_J always has a coefficient one, namely
the exponent d on J and zero elsewhere. -/
def partials (d : ι → ℕ) : Tests ι (Grid.rect d) (Finset ι) where
  b J e := ∏ i, Grid.factor d J (fun i => X i) i (e.val i)
  unit := by
    intro J
    let e := fun i => if i ∈ J then d i else 0
    have he : e ∈ Grid.rect d := Grid.mem_rect.mpr fun i => by unfold e; split <;> simp
    refine ⟨⟨e,he⟩,prod_eq_one fun i _ => ?_⟩
    by_cases hi : i ∈ J <;> simp [Grid.factor,e,hi]

theorem partials_eval (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ) (c : Grid.rect d → ℤ) :
    (partials d).eval J x c = row d J x ⬝ᵥ c := by
  simp only [Tests.eval,partials,dotProduct,row,map_prod]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · by_cases hk : e.val i = d i <;> simp [Grid.factor,hi,hk]
  simp [Grid.factor,hi]

theorem partials_cast {N : ℕ} (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ)
    {c : Grid.rect d → ℤ} {v : Grid.rect d → ZMod N} (hc : ∀ j, (c j : ZMod N) = v j) :
    ((partials d).eval J x c : ZMod N) = atSite d (extend d v) J x := by
  rw [partials_eval,cast_dot,← evaluate,restrict_extend,show (fun j => (c j : ZMod N)) = v from
    funext hc]

theorem partials_size {H : ι → ℕ} (d : ι → ℕ) (hH : ∀ i, 0 < H i) (J : Finset ι)
    {x : ι → ℤ} (hx : x ∈ sites 0 H) {c : Grid.rect d → ℤ} {b : ℕ}
    (hc : ∀ j, (c j).natAbs ≤ boxSize H ^ b) (hn : Fintype.card (Grid.rect d) ≤ boxSize H) :
    ((partials d).eval J x c).natAbs ≤ boxSize H ^ (1 + (∑ i, d i) + b) := by
  rw [partials_eval,pow_add,pow_add,pow_one]
  refine (dot_bound (row_bound d hH hx J 0) hc).trans ?_
  rw [add_zero]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)

def hInt (z : ℤ) := Real.log (max 1 (z.natAbs : ℝ))

theorem hInt_bound {z : ℤ} {M b : ℕ} (hm : 1 ≤ M) (hz : z.natAbs ≤ M^b) :
    hInt z ≤ (b : ℝ) * Real.log M := by
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  rw [← Nat.cast_pow]
  exact max_le (Nat.one_le_cast.mpr (Nat.one_le_pow _ _ hm)) (Nat.cast_le.mpr hz)

theorem hInt_interval {x : ℤ} {H : ℕ} (hh : 0 < H) (hx : x ∈ interval 0 H) :
    hInt x ≤ Real.log H := by
  have hv := mem_interval.mp hx
  simpa using (hInt_bound (M := H) (z := x) (b := 1) hh (by rw [pow_one]; omega))

theorem height_budget (d : ι → ℕ) {H : ι → ℕ} (hH : ∀ i, 0 < H i)
    {x : ι → ℤ} (hx : x ∈ sites 0 H) (J : Finset ι) :
    ∑ i ∈ J, (d i : ℝ) * hInt (x i) ≤ Real.log (budget d (sides H) J) := by
  have hp (i : ι) : 0 < sides H i := zero_lt_one.trans_le (sides_ge_one hH i)
  rw [budget,Real.log_prod (fun i _ => (pow_pos (hp i) _).ne')]
  refine sum_le_sum fun i _ => ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (hInt_interval (hH i) (mem_sites.mp hx i)) (Nat.cast_nonneg _)

end BoxMoments.Geometry
