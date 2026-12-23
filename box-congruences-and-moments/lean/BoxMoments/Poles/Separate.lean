module

public import BoxMoments.Poles.Blocks
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Separating finitely many alternatives by one condition per block

The evaluations in the successive argument can be arbitrary scalar
linear forms on the pole spaces. This avoids a generic-point choice on
the source curve.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Poles

variable {ι k J : Type*} [Field k] [Fintype J] {n : ι → ℕ}

def pairing (x w : J → k) := ∑ j, x j * w j

def test (x a : J → k) : MvPolynomial J k :=
  ∑ j, C (x j - a j) * X j

theorem eval_test (x a w : J → k) : eval w (test x a) = pairing x w - pairing a w := by
  simp only [test,pairing,map_sum,map_mul,eval_C,eval_X,sub_mul,sum_sub_distrib]

theorem test_ne {x a : J → k} (h : x ≠ a) : test x a ≠ 0 := by
  classical
  intro he
  apply h
  funext j
  let w (i : J) : k := if i = j then 1 else 0
  have hf := eval_test x a w
  rw [he,map_zero,eq_comm,sub_eq_zero] at hf
  simpa [pairing,w] using hf

variable [Infinite k]

theorem separate {T : Set (J → k)} (hT : T.Finite) (a : J → k) :
    ∃ w : J → k, ∀ x ∈ T, pairing x w = pairing a w → x = a := by
  classical
  let U := (hT.toFinset).erase a
  let P := ∏ x ∈ U, test x a
  have hn : P ≠ 0 := prod_ne_zero_iff.mpr fun _ hx => test_ne (mem_erase.mp hx).1
  obtain ⟨w,hw⟩ : ∃ w, eval w P ≠ 0 := by
    by_contra! he
    exact hn (MvPolynomial.funext fun w => by rw [he,map_zero])
  refine ⟨w,fun x hx he => ?_⟩
  by_contra ha
  apply hw
  unfold P
  rw [map_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨ha,hT.mem_toFinset.mpr hx⟩)
    (by rw [eval_test,he,sub_self])

theorem separate_blocks {T : Set (Vector n k)} (hT : T.Finite) (a : Vector n k) :
    ∃ w : Vector n k, ∀ x ∈ T, (∀ i, pairing (x i) (w i) = pairing (a i) (w i)) → x = a := by
  choose w hw using fun i => separate (hT.image (fun x => x i)) (a i)
  exact ⟨w,fun x hx he => funext fun i => hw i _ ⟨x,hx,rfl⟩ (he i)⟩

end BoxMoments.Poles
