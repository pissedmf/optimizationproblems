module

public import BoxMoments.Counting.Leading
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Transport of local polynomial tests

The map from modulus h to a multiple Q multiplies an integral lift by
Q/h. It is additive and injective, and commutes with partial extraction
at integer points. Orthogonal prime components can then be added and
their orders multiply.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Adelic

variable {ι κ : Type*} {h Q : ℕ}

def multiplyLift (h Q : ℕ) : ℤ →+ ZMod Q where
  toFun z := ((Q / h : ℕ) : ZMod Q) * (z : ZMod Q)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem multiplyLift_zero (hd : h ∣ Q) : multiplyLift h Q h = 0 := by
  change ((Q / h : ℕ) : ZMod Q) * ((h : ℤ) : ZMod Q) = 0
  rw [Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]

def stretch (hd : h ∣ Q) : ZMod h →+ ZMod Q :=
  ZMod.lift h ⟨multiplyLift h Q, multiplyLift_zero hd⟩

theorem stretch_injective [NeZero Q] (hd : h ∣ Q) : Function.Injective (stretch hd) := by
  have hp := Nat.div_pos (Nat.le_of_dvd (NeZero.pos Q) hd)
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos _))
  apply (ZMod.lift_injective h).mpr
  intro z hz
  change ((Q / h : ℕ) : ZMod Q) * (z : ZMod Q) = 0 at hz
  have hdiv : (Q : ℤ) ∣ ((Q/h : ℕ) : ℤ) * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [Int.cast_mul, Int.cast_natCast] using hz)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply (Int.mul_dvd_mul_iff_left (show ((Q/h : ℕ) : ℤ) ≠ 0 by omega)).mp
  rw [← Int.natCast_mul, Nat.div_mul_cancel hd]
  exact hdiv

theorem stretch_order [NeZero Q] (hd : h ∣ Q) (z : ZMod h) :
    addOrderOf (stretch hd z) = addOrderOf z :=
  addOrderOf_injective _ (stretch_injective hd) _

variable [Fintype ι] [DecidableEq ι]

theorem cast_factor (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ) (e : ι → ℕ) :
    ((∏ i, Grid.factor d J x i (e i) : ℤ) : ZMod h) =
      ∏ i, Grid.factor d J (fun j => (x j : ZMod h)) i (e i) := by
  simp only [Int.cast_prod, Grid.factor, apply_ite (Int.cast : ℤ → ZMod h), Int.cast_pow,
    Int.cast_one, Int.cast_zero]

theorem atSite_hom (f : ZMod h →+ ZMod Q) (d : ι → ℕ) (c : Coeff ι (ZMod h))
    (J : Finset ι) (x : ι → ℤ) :
    atSite d (fun e => f (c e)) J x = f (atSite d c J x) := by
  simp only [atSite, Grid.top, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← cast_factor, ← cast_factor, ← zsmul_eq_mul', ← zsmul_eq_mul', map_zsmul]

theorem atSite_sum (s : Finset κ) (d : ι → ℕ) (c : κ → Coeff ι (ZMod Q))
    (J : Finset ι) (x : ι → ℤ) :
    atSite d (∑ i ∈ s, c i) J x = ∑ i ∈ s, atSite d (c i) J x :=
  Grid.top_sum _ _ _ _ _

theorem atSite_smul (t : ℕ) (d : ι → ℕ) (c : Coeff ι (ZMod Q))
    (J : Finset ι) (x : ι → ℤ) :
    atSite d (fun e => t • c e) J x = t • atSite d c J x := by
  simp only [atSite, nsmul_eq_mul, Grid.top_scale]

theorem order_sum (s : Finset κ) (f : κ → ZMod Q)
    (hco : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (addOrderOf (f i)).Coprime (addOrderOf (f j))) :
    addOrderOf (∑ i ∈ s, f i) = ∏ i ∈ s, addOrderOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he := ih (fun j hj k hk => hco j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    rw [sum_insert hi, prod_insert hi, (AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime,
      he]
    rw [he, Nat.coprime_prod_right_iff]
    intro j hj
    exact hco i (mem_insert_self _ _) j (mem_insert_of_mem hj)
      (ne_of_mem_of_not_mem hj hi).symm

section Global

variable [Fintype κ] {m : κ → ℕ}

/-- A simultaneous lift of all local equations to a common multiple. -/
def combine (hd : ∀ i, m i ∣ Q) (c : (i : κ) → Coeff ι (ZMod (m i))) : Coeff ι (ZMod Q) :=
  ∑ i, (fun e => stretch (hd i) (c i e))

theorem atSite_combine (hd : ∀ i, m i ∣ Q) (c : (i : κ) → Coeff ι (ZMod (m i)))
    (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ) :
    atSite d (combine hd c) J x = ∑ i, stretch (hd i) (atSite d (c i) J x) := by
  simp only [combine, atSite_sum, atSite_hom]

theorem combine_order [NeZero Q] (hd : ∀ i, m i ∣ Q)
    (hco : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (c : (i : κ) → Coeff ι (ZMod (m i))) (d : ι → ℕ) (J : Finset ι) (x : ι → ℤ) :
    addOrderOf (atSite d (combine hd c) J x) = ∏ i, addOrderOf (atSite d (c i) J x) := by
  rw [atSite_combine, order_sum]
  · exact prod_congr rfl fun i _ => stretch_order _ _
  · intro i _ j _ he
    rw [stretch_order, stretch_order]
    have : NeZero (m i) := ⟨(Nat.pos_of_dvd_of_pos (hd i) (NeZero.pos _)).ne'⟩
    have : NeZero (m j) := ⟨(Nat.pos_of_dvd_of_pos (hd j) (NeZero.pos _)).ne'⟩
    exact Nat.Coprime.of_dvd (conductor_dvd _) (conductor_dvd _) (hco i j he)

end Global

end BoxMoments.Adelic
