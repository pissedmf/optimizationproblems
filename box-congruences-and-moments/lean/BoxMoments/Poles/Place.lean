module

public import BoxMoments.Poles.Subspace

/-!
# Contact in the function field of the source curve

An additive valuation has value infinity at zero. We use an integer for
its value only on nonzero functions. Order zero as a contact requirement
imposes no constraint, even at a pole.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles

structure Place (k F : Type*) [Field k] [Field F] [Algebra k F] where
  v : AddValuation F (WithTop ℤ)
  trivial : ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 0

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

def ord (x : F) : ℤ := (P.v x).untopD 0

theorem coe {x : F} (hx : x ≠ 0) : (P.ord x : WithTop ℤ) = P.v x := by
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (P.v.ne_top_iff.mpr hx)
  rw [ord,← hz,WithTop.untopD_coe]

theorem one : P.ord 1 = 0 := by simp [ord,P.v.map_one]

theorem mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x*y) = P.ord x + P.ord y := by
  apply WithTop.coe_injective
  rw [P.coe (mul_ne_zero hx hy),WithTop.coe_add,P.coe hx,P.coe hy,P.v.map_mul]

theorem pow {x : F} (hx : x ≠ 0) (n : ℕ) : P.ord (x^n) = n * P.ord x := by
  induction n with
  | zero => simp [P.one]
  | succ n ih =>
    rw [pow_succ,P.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem prod {ι : Type*} (A : Finset ι) (x : ι → F) (h : ∀ i ∈ A, x i ≠ 0) :
    P.ord (∏ i ∈ A, x i) = ∑ i ∈ A, P.ord (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,P.one]
  | @insert j A hj ih =>
    have hg : ∀ i ∈ A, x i ≠ 0 := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert hj,sum_insert hj,P.mul (h j (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hg),
      ih hg]

def vanish (m : ℕ) : Submodule k F where
  carrier := {x | m = 0 ∨ ((m:ℤ) : WithTop ℤ) ≤ P.v x}
  zero_mem' := Or.inr (by rw [P.v.map_zero]; exact le_top)
  add_mem' := by
    rintro x y (h|h) (g|g) <;> first | exact Or.inl h | exact Or.inl g | exact Or.inr (P.v.map_le_add h g)
  smul_mem' := by
    rintro a x (h|h)
    · exact Or.inl h
    right
    by_cases ha : a = 0
    · rw [ha,zero_smul,P.v.map_zero]; exact le_top
    rw [Algebra.smul_def,P.v.map_mul,P.trivial a ha,zero_add]
    exact h

theorem mem {m : ℕ} {x : F} :
    x ∈ P.vanish m ↔ m = 0 ∨ x = 0 ∨ (m:ℤ) ≤ P.ord x := by
  change (_ ∨ _ ≤ P.v x) ↔ _
  by_cases hx : x = 0
  · simp [hx,P.v.map_zero]
  rw [← P.coe hx,WithTop.coe_le_coe]
  simp [hx]

open Classical in
def cap (a : ℕ) (x : F) : ℕ := if x = 0 then a else min a (P.ord x).toNat

theorem cap_iff {a m : ℕ} {x : F} (hm : m ≤ a) : m ≤ P.cap a x ↔ x ∈ P.vanish m := by
  classical
  rw [cap,P.mem]
  by_cases hx : x = 0
  · simp [hx,hm]
  simp only [hx,ite_false,false_or]
  omega

theorem residual {m b : ℕ} {x y : F} (hx : x ≠ 0) (hb : P.ord x ≤ b)
    (h : x*y ∈ P.vanish m) : y ∈ P.vanish (m-b) := by
  rw [P.mem] at h ⊢
  by_cases hy : y = 0
  · exact Or.inr (Or.inl hy)
  rw [P.mul hx hy] at h
  rcases h with h|h|h
  · exact Or.inl (by omega)
  · exact (mul_ne_zero hx hy h).elim
  omega

end Place

end BoxMoments.Poles
