module

public import ModularHyperbolas.Counting
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Integer multiplicities and the range with a long side

The first lemma identifies the counting convention literally with the offsets
in Section 1. We also prove the unit estimate without any geometric hypotheses
if one side has length at least the modulus.
-/

@[expose] public section

namespace ModularHyperbolas

open Finset Function

variable {n q : ℕ} (a : Fin n → ℤ) (H : Fin n → ℕ) (c : (ZMod q)ˣ)

/-- Passing from offsets to translated integer points is a bijection. -/
theorem offset_count :
    ((sites 0 H).filter fun x => (∏ i, ((a i + x i : ℤ) : ZMod q)) = (c : ZMod q)).card =
      (fibre a H c).card := by
  refine card_bij' (fun x _ => a + x) (fun x _ => x - a) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hs, hc⟩ := mem_filter.mp hx
    refine mem_fibre.mpr ⟨fun i => ?_, hc⟩
    have := mem_sites.mp hs i
    simp only [Pi.zero_apply, Pi.add_apply] at *
    omega
  · intro x hx
    obtain ⟨hs, hc⟩ := mem_fibre.mp hx
    refine mem_filter.mpr ⟨mem_sites.mpr (fun i => ?_), ?_⟩
    · have := hs i
      simp only [Pi.zero_apply, Pi.sub_apply]
      omega
    · simpa only [Pi.sub_apply, add_sub_cancel, productMod] using hc
  · intro x _
    exact add_sub_cancel_left a x
  · intro x _
    exact add_sub_cancel a x

/-- Inside a unit fibre, all but one integer coordinate determine the last
residue, even for a nonprime modulus. -/
theorem last_residue {x y : Fin n → ℤ} (hx : x ∈ fibre a H c) (hy : y ∈ fibre a H c)
    (j : Fin n) (h : ∀ i, i ≠ j → x i = y i) : (x j : ZMod q) = (y j : ZMod q) := by
  let z := ∏ i ∈ univ.erase j, (x i : ZMod q)
  have hx' : (x j : ZMod q) * z = (c : ZMod q) :=
    (mul_prod_erase _ (fun i => (x i : ZMod q)) (mem_univ j)).trans (mem_fibre.mp hx).2
  have hunit : IsUnit z :=
    isUnit_of_dvd_unit ⟨(x j : ZMod q), hx'.symm.trans (mul_comm _ _)⟩ c.isUnit
  have heq : z = ∏ i ∈ univ.erase j, (y i : ZMod q) :=
    prod_congr rfl fun i hi => congrArg Int.cast (h i (mem_erase.mp hi).1)
  apply hunit.mul_right_cancel
  rw [hx', heq, mul_prod_erase _ (fun i => (y i : ZMod q)) (mem_univ j)]
  exact (mem_fibre.mp hy).2.symm

/-- Shifting the last coordinate by the `q` possible offsets packs disjoint
copies of the fibre into a box enlarged by just `q - 1` sites. -/
theorem packing (j : Fin n) :
    (fibre a H c).card * q ≤ (H j + (q - 1)) * ∏ i ∈ univ.erase j, H i := by
  let t := fibre a H c ×ˢ range q
  let K := update H j (H j + (q - 1))
  let f : (Fin n → ℤ) × ℕ → Fin n → ℤ := fun p => update p.1 j (p.1 j + p.2)
  have hmap : Set.MapsTo f ↑t ↑(sites a K) := by
    rintro ⟨x,u⟩ hu
    obtain ⟨hx, hu⟩ := mem_product.mp hu
    change x ∈ fibre a H c at hx
    have huq : u < q := mem_range.mp hu
    apply mem_sites.mpr
    intro i
    have := (mem_fibre.mp hx).1 i
    by_cases hi : i = j
    · subst i
      simp only [K, f, update_self]
      omega
    · simpa only [K, f, update_of_ne hi] using this
  have hinj : Set.InjOn f ↑t := by
    rintro ⟨x,u⟩ hu ⟨y,v⟩ hv h
    obtain ⟨hx, hu⟩ := mem_product.mp hu
    obtain ⟨hy, hv⟩ := mem_product.mp hv
    have hoff (i : Fin n) (hi : i ≠ j) : x i = y i := by
      simpa only [f, update_of_ne hi] using congrFun h i
    have hj : x j + (u : ℤ) = y j + v := by
      simpa only [f, update_self] using congrFun h j
    have hm := congrArg (Int.cast : ℤ → ZMod q) hj
    simp only [Int.cast_add, Int.cast_natCast, last_residue a H c hx hy j hoff,
      add_right_inj] at hm
    have huv := ((ZMod.natCast_eq_natCast_iff u v q).mp hm).eq_of_lt_of_lt
      (mem_range.mp hu) (mem_range.mp hv)
    refine Prod.ext (funext fun i => ?_) huv
    by_cases hi : i = j
    · subst i
      change x j = y j
      omega
    · exact hoff i hi
  have h := card_le_card_of_injOn _ hmap hinj
  rw [card_sites, volume, ← mul_prod_erase _ K (mem_univ j)] at h
  have heq : ∏ i ∈ univ.erase j, K i = ∏ i ∈ univ.erase j, H i :=
    prod_congr rfl fun i hi => update_of_ne (mem_erase.mp hi).1 _ _
  rw [heq] at h
  simpa only [t, K, card_product, card_range, update_self] using h

/-- An unconditional special case of the counting bound, in all dimensions. -/
theorem long_side (j : Fin n) (hj : q ≤ H j) :
    (fibre a H c).card * q ≤ 2 * volume H := by
  apply (packing a H c j).trans
  rw [volume, ← mul_prod_erase _ H (mem_univ j), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end ModularHyperbolas
