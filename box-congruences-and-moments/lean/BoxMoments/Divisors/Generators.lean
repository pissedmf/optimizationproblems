module

public import BoxMoments.Divisors.Specialize
public import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Finite generation for families

Only the coefficients in the two supports, the change parameters and
finitely many quotients of coefficients are needed as generators.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Divisors

variable {α : Type*} {p : α → ℕ}

abbrev FamilyAlgebra (α : Type*) := Subalgebra ℚ (α → ℚ)

def Supply (p : α → ℕ) (T : FamilyAlgebra α → Prop) :=
  ∃ s : Finset (α → ℚ), (∀ z ∈ s, Small p z) ∧ ∀ S : FamilyAlgebra α,
    (∀ z ∈ s, z ∈ S) → T S

namespace Supply

variable {A B : FamilyAlgebra α → Prop}

theorem run (hp : ∀ a, (p a).Prime) (h : Supply p A) :
    ∃ S : FamilyAlgebra α, Algebra.FiniteType ℚ S ∧ (∀ z ∈ S, Bounded p z) ∧ A S := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨Algebra.adjoin ℚ (s : Set (α → ℚ)),Algebra.FiniteType.adjoin_of_finite s.finite_toSet,
    fun _ hz => bounded_adjoin hp (s := s) hs hz,ht _ (fun _ hz => Algebra.subset_adjoin hz)⟩

theorem single {x : α → ℚ} (hx : Small p x) : Supply p (fun S => x ∈ S) := by
  classical
  exact ⟨{x},by simpa,fun _ h => h x (mem_singleton_self _)⟩

theorem and (ha : Supply p A) (hb : Supply p B) : Supply p (fun S => A S ∧ B S) := by
  classical
  obtain ⟨s,hs,h₁⟩ := ha
  obtain ⟨t,ht,h₂⟩ := hb
  exact ⟨s ∪ t,fun z hz => (mem_union.mp hz).elim (hs z) (ht z),
    fun S h => ⟨h₁ S (fun z hz => h z (mem_union_left _ hz)),
      h₂ S (fun z hz => h z (mem_union_right _ hz))⟩⟩

theorem all {ι : Type*} (s : Finset ι) {g : ι → FamilyAlgebra α → Prop}
    (h : ∀ i ∈ s, Supply p (g i)) : Supply p (fun S => ∀ i ∈ s, g i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

variable {F : (α → ℚ)[X]} {u : α → ℚ}

theorem coeffs (hf : ∀ i, Small p (F.coeff i)) :
    Supply p fun S => ∃ f : S[X], f.map S.val.toRingHom = F := by
  have ht := all F.support (g := fun i S => F.coeff i ∈ S) (fun i _ => single (hf i))
  obtain ⟨s,hs,ht⟩ := ht
  refine ⟨s,hs,fun S h => ?_⟩
  apply (mem_map_rangeS S.val.toRingHom).mpr
  intro i
  have hm : F.coeff i ∈ S := by
    by_cases hi : i ∈ F.support
    · exact ht S h i hi
    · rw [mem_support_iff,not_not] at hi
      rw [hi]; exact S.zero_mem
  exact ⟨⟨_,hm⟩,rfl⟩

end Supply

def Within (p : α → ℕ) (u : α → ℚ) (F : (α → ℚ)[X]) :=
  F.coeff 0 = 1 ∧ ∀ i, 0 < i → ∃ z, Small p z ∧ F.coeff i = u*z

theorem Within.supply {u : α → ℚ} {F : (α → ℚ)[X]} (h : Within p u F) :
    Supply p fun S => ∀ (f : S[X]) (t : S), f.map S.val.toRingHom = F → t.val = u → Levels t f := by
  let A (i : ℕ) (S : FamilyAlgebra α) := ∃ z ∈ S, F.coeff i = u * z
  have hs : ∀ i ∈ F.support.erase 0, Supply p (A i) := by
    intro i hi
    obtain ⟨z,hz,he⟩ := h.2 i (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
    obtain ⟨s,hs,hg⟩ := Supply.single hz
    exact ⟨s,hs,fun S ht => ⟨z,hg S ht,he⟩⟩
  obtain ⟨s,hs,ht⟩ := Supply.all _ hs
  refine ⟨s,hs,fun S hh f t hf hu => ?_⟩
  have hi : Function.Injective S.val.toRingHom := Subtype.val_injective
  refine ⟨hi ?_,fun i hpos => ?_⟩
  · rw [← coeff_map,hf,h.1,map_one]
  by_cases hm : i ∈ F.support
  · obtain ⟨z,hz,he⟩ := ht S hh i (mem_erase.mpr ⟨hpos.ne',hm⟩)
    refine ⟨⟨z,hz⟩,hi ?_⟩
    rw [← coeff_map,hf,_root_.map_mul,he,← hu]
    rfl
  · rw [mem_support_iff,not_not] at hm
    have hz : f.coeff i = 0 := hi (by rw [← coeff_map,hf,hm,map_zero])
    rw [hz]; exact dvd_zero _

end BoxMoments.Divisors
