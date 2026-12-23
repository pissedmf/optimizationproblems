module

public import BoxMoments.Arithmetic.Conductor
public import BoxMoments.Polynomial.Grid

/-!
# Clearing denominators

The coefficient calculation works for all degrees and composite moduli.
Inverses are used only at inputs where the corresponding evaluation is a unit.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments

theorem product_unit {R κ : Type*} [CommMonoid R] (s : Finset κ) (f : κ → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Separate numerators and monic denominators. The coefficient convention
also makes sense in the trivial residue ring. -/
structure RationalData {ι : Type*} (q : ℕ) (d : ι → ℕ) where
  P : ι → Polynomial (ZMod q)
  Q : ι → Polynomial (ZMod q)
  small : ∀ i, (P i).natDegree < d i
  bound : ∀ i, (Q i).natDegree ≤ d i
  monic : ∀ i, (Q i).coeff (d i) = 1

namespace RationalData

variable {ι : Type*} {q : ℕ} {d : ι → ℕ}

/-- A direct constructor from the degree and monicity hypotheses in Theorem 7.2. -/
def ofMonic (P Q : ι → Polynomial (ZMod q))
    (hP : ∀ i, (P i).natDegree < d i) (hQ : ∀ i, (Q i).natDegree = d i)
    (hm : ∀ i, (Q i).Monic) : RationalData q d :=
  ⟨P, Q, hP, fun i => (hQ i).le, fun i => by rw [← hQ i, (hm i).coeff_natDegree]⟩

def inverseData (q : ℕ) : RationalData q (fun _ : ι => 1) where
  P := fun _ => 1
  Q := fun _ => X
  small := fun _ => by simp
  bound := fun _ => natDegree_X_le
  monic := fun _ => coeff_X_one

variable (D : RationalData q d)

/-- Phase at an integer input, before choosing signs. -/
def phase (c : ι → ZMod q) (i : ι) (a : ℤ) :=
  c i * (D.P i).eval (a : ZMod q) * ((D.Q i).eval (a : ZMod q))⁻¹

theorem inverse_phase (c : ι → ZMod q) :
    (inverseData q).phase c = fun i => reciprocal (c i) := by
  funext i a
  simp [phase, inverseData, reciprocal]

theorem order_phase (c : ι → ZMod q) (i : ι) (a : ℤ)
    (hp : IsUnit ((D.P i).eval (a : ZMod q))) (hu : IsUnit ((D.Q i).eval (a : ZMod q))) :
    addOrderOf (D.phase c i a) = addOrderOf (c i) := by
  rw [phase, conductor_mul_unit _ (unit_inverse hu), conductor_mul_unit _ hp]

def signed (σ : ι → Bool) (c : ι → ZMod q) (i : ι) := if σ i then -c i else c i

theorem phase_signed (σ : ι → Bool) (c : ι → ZMod q) :
    D.phase (signed σ c) = orient σ (D.phase c) := by
  funext i a
  cases hi : σ i <;> simp [phase, signed, orient, hi]

variable [DecidableEq ι] [Fintype ι]

/-- Replace the i-th denominator with its numerator. -/
def term (i j : ι) := if j = i then D.P j else D.Q j

/-- Coefficients of the polynomial obtained after clearing the equation. -/
def cleared (c : ι → ZMod q) (t : ZMod q) : Coeff ι (ZMod q) :=
  (∑ i, (fun e => c i * Grid.separate (D.term i) e)) -
    (fun e => t * Grid.separate D.Q e)

/-- Product of the unextracted denominator values. -/
def remaining (J : Finset ι) (x : ι → ℤ) :=
  ∏ i ∈ Jᶜ, (D.Q i).eval (x i : ZMod q)

theorem remaining_unit (J : Finset ι) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) :
    IsUnit (D.remaining J x) := product_unit _ _ fun i _ => hu i

theorem top_den (J : Finset ι) (x : ι → ℤ) :
    Grid.top d (Grid.separate D.Q) J (fun i => (x i : ZMod q)) = D.remaining J x := by
  rw [Grid.top_separate _ _ D.bound]
  unfold remaining
  rw [← univ_inter Jᶜ, ← prod_ite_mem]
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ J <;> simp [hi, D.monic]

theorem top_term (J : Finset ι) (x : ι → ℤ) (i : ι)
    (hu : IsUnit ((D.Q i).eval (x i : ZMod q))) :
    Grid.top d (Grid.separate (D.term i)) J (fun j => (x j : ZMod q)) =
      (if i ∈ Jᶜ then (D.P i).eval (x i : ZMod q) * ((D.Q i).eval (x i : ZMod q))⁻¹
        else 0) * D.remaining J x := by
  have h (j : ι) : (D.term i j).natDegree ≤ d j := by
    rw [term]
    split <;> first | exact (D.small _).le | exact D.bound _
  let u := if i ∈ Jᶜ then (D.P i).eval (x i : ZMod q) * ((D.Q i).eval (x i : ZMod q))⁻¹
           else 0
  have he : (∏ j, if j = i then u else 1) = u := by
    rw [prod_ite_eq' univ i (fun _ => u), ite_eq_left (mem_univ i)]
  rw [Grid.top_separate _ _ h, ← D.top_den, Grid.top_separate _ _ D.bound]
  change _ = u * _
  rw [← he, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    by_cases hi : i ∈ J
    · simp [term, hi, u, coeff_eq_zero_of_natDegree_lt (D.small i)]
    · simp [term, hi, u, mul_assoc, ZMod.inv_mul_of_unit _ hu]
  · simp [term, hj]

theorem top_cleared (c : ι → ZMod q) (t : ZMod q) (J : Finset ι) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) :
    Grid.top d (D.cleared c t) J (fun i => (x i : ZMod q)) =
      ((∑ i ∈ Jᶜ, D.phase c i (x i)) - t) * D.remaining J x := by
  rw [cleared, Grid.top_sub, Grid.top_sum, Grid.top_scale, D.top_den, sub_mul]
  congr 1
  rw [← univ_inter Jᶜ, ← sum_ite_mem, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Grid.top_scale, D.top_term J x i (hu i)]
  split <;> simp [phase, mul_assoc]

/-- On the fibre every extracted coefficient is a unit times the negative
of the corresponding subsum. This includes the empty extraction. -/
theorem top_at_solution (c : ι → ZMod q) (t : ZMod q) (J : Finset ι) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) (ht : total (D.phase c) x = t) :
    Grid.top d (D.cleared c t) J (fun i => (x i : ZMod q)) =
      -(∑ i ∈ J, D.phase c i (x i)) * D.remaining J x := by
  rw [D.top_cleared c t J x hu, ← ht, total, ← sum_add_sum_compl J]
  ring

theorem vanishes (c : ι → ZMod q) (t : ZMod q) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) (ht : total (D.phase c) x = t) :
    Grid.top d (D.cleared c t) ∅ (fun i => (x i : ZMod q)) = 0 := by
  simp only [D.top_at_solution c t ∅ x hu ht, sum_empty, neg_zero, zero_mul]

theorem order_top (c : ι → ZMod q) (t : ZMod q) (J : Finset ι) (x : ι → ℤ)
    (hu : ∀ i, IsUnit ((D.Q i).eval (x i : ZMod q))) (ht : total (D.phase c) x = t) :
    addOrderOf (Grid.top d (D.cleared c t) J (fun i => (x i : ZMod q))) =
      addOrderOf (∑ i ∈ J, D.phase c i (x i)) := by
  rw [D.top_at_solution c t J x hu ht, conductor_mul_unit _ (D.remaining_unit J x hu),
    addOrderOf_neg]

end RationalData

end BoxMoments
