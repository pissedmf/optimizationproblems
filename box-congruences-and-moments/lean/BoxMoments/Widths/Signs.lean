module

public import BoxMoments.Widths.Cover

/-!
# Signed tuples for the two repeated estimates
-/

@[expose] public section

noncomputable section

open Finset ComplexConjugate

namespace BoxMoments.Widths

variable {q : ℕ} {a b : Input q} {d : Dilations q} {ε A : ℝ}

def Input.flip (a : Input q) : Input q :=
  {a with c := -a.c, w := fun x => conj (a.w x), unit := a.unit.neg}

theorem Input.phase_unit (a : Input q) (x : ℤ) (hx : x ∈ a.s) :
    IsUnit (a.phase x) :=
  a.unit.mul (IsUnit.of_mul_eq_one (x : ZMod q)
    (by rw [mul_comm,ZMod.mul_inv_of_unit _ (a.units x hx)]))

theorem Input.flip_phase (a : Input q) :
    a.flip.phase = fun x => -a.phase x := by
  funext x
  simp [Input.phase,Input.flip,reciprocal]

@[simp] theorem Input.flip_length (a : Input q) : a.flip.length = a.length := rfl

@[simp] theorem Input.flip_square (a : Input q) : a.flip.square = a.square := by
  simp [Input.square,Input.flip,mass]

variable [NeZero q]

@[simp] theorem Input.flip_value (a : Input q) (u : ZMod q) : a.flip.value u = a.value u := by
  rw [Input.value,Input.flip_phase]
  change ‖wave a.s (fun x => -a.phase x) (fun x => conj (a.w x)) u‖^2 = _
  rw [wave_neg,Complex.norm_conj]
  rfl

theorem full_three (ha : ∀ x ∈ a.s, d ∈ keep (a.phase x)) (hb : Same b d) :
    Full ![a,b,b.flip] := by
  intro x hx
  replace hx := mem_box.mp hx
  have h := adequate_one (a.phase_unit (x 0) (hx 0)) (ha (x 0) (hx 0))
    (hb (x 1) (hx 1) (x 2) (hx 2))
  rw [subtotal,subsum,Fin.sum_univ_three]
  change q ≤ 2 * addOrderOf (a.phase (x 0) + b.phase (x 1) + b.flip.phase (x 2))
  rwa [Input.flip_phase,← sub_eq_add_neg]

theorem full_four (ha : ∀ x ∈ a.s, d ∈ keep (a.phase x + a.phase x))
    (hs : Same a d) (hb : Same b d) : Full ![a,a,b,b.flip] := by
  intro x hx
  replace hx := mem_box.mp hx
  have h := adequate_two (a.phase_unit (x 0) (hx 0)) (ha (x 0) (hx 0))
    (hs (x 1) (hx 1) (x 0) (hx 0)) (hb (x 2) (hx 2) (x 3) (hx 3))
  rw [subtotal,subsum,Fin.sum_univ_four]
  change q ≤ 2 * addOrderOf
    (a.phase (x 0) + a.phase (x 1) + b.phase (x 2) + b.flip.phase (x 3))
  rwa [Input.flip_phase,← sub_eq_add_neg]

theorem three_power (a b : Input q) :
    moment ![a,b,b.flip] univ = pairPower a b 1 2 := by
  simp [moment,pairPower,Fin.prod_univ_three,sq,mul_assoc]

theorem four_power (a b : Input q) :
    moment ![a,a,b,b.flip] univ = pairPower a b 2 2 := by
  simp [moment,pairPower,Fin.prod_univ_four,sq,mul_assoc]

omit [NeZero q] in
theorem three_cost (a b : Input q) : bound ![a,b,b.flip] univ ε A = cost a b 1 2 ε A := by
  simp [bound,widths,squares,cost,scaleTerm,Fin.prod_univ_three,sq,mul_assoc]

omit [NeZero q] in
theorem four_cost (a b : Input q) : bound ![a,a,b,b.flip] univ ε A = cost a b 2 2 ε A := by
  simp [bound,widths,squares,cost,scaleTerm,Fin.prod_univ_four,sq,mul_assoc]

theorem three_reduce {r : ℕ} [NeZero r] (hr : r ∣ q) (a b : Input q) :
    pairPower a b 1 2 ≤ pairPower (a.reduce hr) (b.reduce hr) 1 2 := by
  have h := reduced_moment ![a,b,b] hr
  simpa [moment,pairPower,Fin.prod_univ_three,sq,mul_assoc] using h

theorem four_reduce {r : ℕ} [NeZero r] (hr : r ∣ q) (a b : Input q) :
    pairPower a b 2 2 ≤ pairPower (a.reduce hr) (b.reduce hr) 2 2 := by
  have h := reduced_moment ![a,a,b,b] hr
  simpa [moment,pairPower,Fin.prod_univ_four,sq,mul_assoc] using h

end BoxMoments.Widths
