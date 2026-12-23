module

public import BoxMoments.Poles.Place

/-!
# The degree paid at a pole

Use the product formula on the source curve. For a nonzero function in
L(B), its order plus B is an effective divisor of degree deg B. Only its
coefficients at the finitely many contact points will be charged.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Poles

structure Curve (k F α : Type*) [Field k] [Field F] [Algebra k F] where
  place : α → Place k F
  principal : ∀ x : F, x ≠ 0 → ∃ T : Finset α,
    (∀ p ∉ T, (place p).ord x = 0) ∧ ∑ p ∈ T, (place p).ord x = 0

namespace Curve

variable {k F α : Type*} [Field k] [Field F] [Algebra k F] (C : Curve k F α)

def degree (B : α →₀ ℕ) : ℕ := ∑ p ∈ B.support, B p

def bounded (B : α →₀ ℕ) (x : F) := ∀ p, -(B p:ℤ) ≤ (C.place p).ord x

def charge (B : α →₀ ℕ) (x : F) (p : α) :=
  ((C.place p).ord x + (B p : ℤ)).toNat

theorem charge_ge (B : α →₀ ℕ) (x : F) (p : α) :
    (C.place p).ord x ≤ (C.charge B x p : ℤ) := by
  unfold charge
  omega

variable {C} {B : α →₀ ℕ} {x : F}

theorem sum_charge (h : C.bounded B x) (hx : x ≠ 0) (s : Finset α) :
    ∑ p ∈ s, C.charge B x p ≤ degree B := by
  classical
  obtain ⟨T,hT,ht⟩ := C.principal x hx
  let U := s ∪ B.support ∪ T
  have hs : s ⊆ U := subset_union_left.trans subset_union_left
  have hB : B.support ⊆ U := subset_union_right.trans subset_union_left
  have h₁ : ∑ p ∈ U, (C.place p).ord x = 0 :=
    (sum_subset (show T ⊆ U from subset_union_right) (fun p _ hp => hT p hp)).symm.trans ht
  have h₂ : ∑ p ∈ U, B p = degree B :=
    (sum_subset hB (fun p _ hp => Finsupp.notMem_support_iff.mp hp)).symm
  apply (sum_le_sum_of_subset_of_nonneg (f := C.charge B x) hs (fun _ _ _ => Nat.zero_le _)).trans
  apply le_of_eq
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  have he (p) : (C.charge B x p : ℤ) = (C.place p).ord x + (B p:ℤ) :=
    Int.toNat_of_nonneg (by have := h p; omega)
  simp only [he,sum_add_distrib,h₁,zero_add,← Nat.cast_sum,h₂]

theorem contacts {J : Type*} [Fintype J] (h : C.bounded B x) (hx : x ≠ 0) (q : J ↪ α) :
    ∑ i, C.charge B x (q i) ≤ degree B := by
  classical
  have he := sum_charge h hx (univ.image q)
  rwa [sum_image q.injective.injOn] at he

theorem finite_zeros (C : Curve k F α) {x : F} (hx : x ≠ 0) :
    {p | 0 < (C.place p).ord x}.Finite := by
  obtain ⟨T,ht,_⟩ := C.principal x hx
  refine T.finite_toSet.subset fun p hp => ?_
  by_contra hn
  exact (show 0 < (C.place p).ord x from hp).ne (ht p hn).symm

end Curve

end BoxMoments.Poles
