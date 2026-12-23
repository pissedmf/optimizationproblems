module

public import BoxMoments.Ratio.Hensel

/-!
# A finite alphabet for roots, uniform in the prime

For a good prime label by a root over its residue field. For a divisor
of Δ the entire initial residue space has size at most Δ².
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace BoxMoments.Pairing.Local.Ratio

variable {p k Δ B : ℕ} {P : ℤ[X]}

theorem number {α : Type*} (s : Finset α) (hb : 0 < B) (hs : s.card ≤ B) :
    ∃ l : α → Fin B, Set.InjOn l s := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin B) by simpa using hs)
  refine ⟨fun x => if hx : x ∈ s then e ⟨x,hx⟩ else ⟨0,hb⟩,?_⟩
  intro x hx y hy he
  rw [mem_coe] at hx hy
  simp only [dite_eq_left hx,dite_eq_left hy] at he
  exact congrArg Subtype.val (e.injective he)

theorem polynomial_nonzero (hb : Bezout P Δ) (hd : ¬p ∣ Δ) :
    P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hz
  obtain ⟨U,V,he⟩ := hb
  have ht := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) he
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,hz,
    derivative_zero,zero_mul,zero_mul,zero_add,map_C,eq_comm,C_eq_zero] at ht
  exact hd ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using ht))

theorem first_digit (hp : p.Prime) (hb : Bezout P Δ) (hd : ¬p ∣ Δ)
    (hB : 0 < B) (hl : P.natDegree ≤ B) :
    ∃ l : ℤ → Fin B, ∀ x y, Root P p 1 x → Root P p 1 y →
      l x = l y → (p : ℤ) ∣ y-x := by
  let : Fact p.Prime := ⟨hp⟩
  let R := P.map (Int.castRingHom (ZMod p))
  have hu : R.roots.toFinset.card ≤ B := (Multiset.toFinset_card_le _).trans
    ((card_roots' R).trans (natDegree_map_le.trans hl))
  obtain ⟨l,h⟩ := number _ hB hu
  have hm (x : ℤ) (hx : Root P p 1 x) : (x : ZMod p) ∈ R.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (polynomial_nonzero hb hd),IsRoot.def]
    rw [root_iff,pow_one] at hx
    exact hx
  exact ⟨fun x => l (x : ZMod p), fun x y hx hy he =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h (hm _ hx) (hm _ hy) he)⟩

theorem root_marks (hp : p.Prime) (hb : Bezout P Δ) (hΔ : 0 < Δ)
    (hB : 0 < B) (hl : P.natDegree ≤ B) (hΔ' : Δ^2 ≤ B) (hk : 0 < k) :
    ∃ l : ℤ → Fin B, ∀ x y, Root P p k x → Root P p k y →
      l x = l y → (p : ℤ)^(ord p Δ + 1) ∣ y-x := by
  by_cases hd : p ∣ Δ
  · let : NeZero p := ⟨hp.ne_zero⟩
    have hu : p^(ord p Δ+1) ≤ B := by
      rw [pow_succ]
      exact (Nat.mul_le_mul (Nat.le_of_dvd hΔ (Nat.ordProj_dvd Δ p))
        (Nat.le_of_dvd hΔ hd)).trans (by rwa [← sq])
    obtain ⟨l,h⟩ := number (univ : Finset (ZMod (p^(ord p Δ+1)))) hB
      (by rwa [card_univ,ZMod.card])
    exact ⟨fun x => l (x : ZMod (p^(ord p Δ+1))),fun x y _ _ he =>
      (cast_eq_iff _ _ _ _).mp (h (mem_univ _) (mem_univ _) he).symm⟩
  · obtain ⟨l,h⟩ := first_digit hp hb hd hB hl
    refine ⟨l,fun x y hx hy he => ?_⟩
    rw [ord,Nat.factorization_eq_zero_of_not_dvd hd,zero_add,pow_one]
    exact h _ _ (hx.down hk) (hy.down hk) he

end BoxMoments.Pairing.Local.Ratio
