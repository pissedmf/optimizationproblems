module

public import BoxMoments.Local.Basic

/-!
# Separating roots at the first digit

The rank of a root is chosen within the fibre of its own power.
The same alphabet can be used for every possible value of that power.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Pairing.Local

theorem label_fibres {α β : Type*} [Fintype α] [DecidableEq β] {B : ℕ}
    (f : α → β) (hb : 0 < B) (h : ∀ t, (fibre univ f t).card ≤ B) :
    ∃ l : α → Fin B, ∀ x y, l x = l y → f x = f y → x = y := by
  classical
  have h₁ (t : β) : ∃ l : α → Fin B, Set.InjOn l (fibre univ f t) := by
    have hu : Fintype.card (fibre univ f t) ≤ Fintype.card (Fin B) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact h t
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hu
    refine ⟨fun x => if hx : x ∈ fibre univ f t then g ⟨x,hx⟩ else ⟨0,hb⟩,?_⟩
    intro x hx y hy he
    rw [mem_coe] at hx hy
    simp only [dite_eq_left hx,dite_eq_left hy] at he
    exact congrArg Subtype.val (g.injective he)
  choose l hl using h₁
  refine ⟨fun x => l (f x) x,?_⟩
  intro x y he hf
  change l (f x) x = l (f y) y at he
  rw [hf] at he
  exact hl (f y) (mem_filter.mpr ⟨mem_univ _,hf⟩) (mem_filter.mpr ⟨mem_univ _,rfl⟩) he

theorem power_marks {p B n : ℕ} (hp : p.Prime) (hn : 0 < n) (hb : n ≤ B) :
    ∃ l : ℤ → Fin B, ∀ x y : ℤ, l x = l y → (p : ℤ) ∣ x^n-y^n → (p : ℤ) ∣ x-y := by
  let : Fact p.Prime := ⟨hp⟩
  let f := fun x : ZMod p => x^n
  have h (t : ZMod p) : (fibre univ f t).card ≤ B := by
    have hs : fibre univ f t ⊆ (X^n-C t).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero hn _),IsRoot.def,
        eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
      exact (mem_filter.mp hx).2
    exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_X_pow_sub_C t).le.trans hb)))
  obtain ⟨l,hl⟩ := label_fibres f (hn.trans_le hb) h
  refine ⟨fun x => l (x : ZMod p),?_⟩
  intro x y he hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_pow,
    sub_eq_zero] at hd
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hl _ _ he hd).symm

end BoxMoments.Pairing.Local
