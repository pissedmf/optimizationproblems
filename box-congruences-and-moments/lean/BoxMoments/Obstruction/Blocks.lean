module

public import BoxMoments.Obstruction.Unique

/-!
# Counting candidate vectors by short intervals

With the third entry fixed, each of the two outer tests determines
a residue of a long entry. One quotient per entry then suffices.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Finset

variable {P T p r s : ℕ} {a a' b c : ℕ} {x y : Triple}

def rangeT (T : ℕ) := Icc (-(T:ℤ)) (T:ℤ)

def blocks (T : ℕ) := rangeT T ×ˢ (rangeT T ×ˢ rangeT T)

def block (P : ℕ) (x : Triple) : Triple := (one x / P,two x / P,three x)

theorem blocks_card (T : ℕ) : (blocks T).card = (2*T+1)^3 := by
  have hc : (rangeT T).card = 2*T+1 := by rw [rangeT,Int.card_Icc]; omega
  rw [blocks,card_product,card_product,hc]
  ring

theorem block_range (hp : 0 < P) {u : ℤ} (hu : u.natAbs ≤ P*T) : u / P ∈ rangeT T := by
  have hp' : (0:ℤ) < P := by exact_mod_cast hp
  have ht : (↑(P*T):ℤ) = T*(P:ℤ) := by rw [Nat.cast_mul,mul_comm]
  rw [rangeT,mem_Icc,Int.le_ediv_iff_mul_le hp',Int.ediv_le_iff_le_mul hp',neg_mul]
  omega

theorem Window.block_mem (h : Window P T x) (hp : 0 < P) : block P x ∈ blocks T :=
  mem_product.mpr ⟨block_range hp h.1,mem_product.mpr ⟨block_range hp h.2.1,
    (show three x ∈ rangeT T from mem_Icc.mpr (by have := h.2.2; omega))⟩⟩

theorem block_inj (hp : 0 < P) (hl : P ≤ p) {x y : ℤ} (hq : x / P = y / P)
    (hz : (x:ZMod p) = y) : x = y := by
  have hp' : (0:ℤ) < P := by exact_mod_cast hp
  have hx := Int.emod_add_mul_ediv x (P:ℤ)
  have hy := Int.emod_add_mul_ediv y (P:ℤ)
  rw [hq] at hx
  have hh := Int.emod_nonneg x hp'.ne'
  have hk := Int.emod_nonneg y hp'.ne'
  have hi := Int.emod_lt_of_pos x hp'
  have hj := Int.emod_lt_of_pos y hp'
  exact sub_eq_zero.mp (to_zero (by omega : (x-y).natAbs < p)
    (by rw [Int.cast_sub,hz,sub_self]))

theorem Tests.equal (h : Primes P p r s) (hc : c ∈ Side P)
    (hu : Tests p r s (a,b,c) x) (hv : Tests p r s (a',b,c) y)
    (he : block P x = block P y) : x = y := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  obtain ⟨hb,ht⟩ := Prod.mk.inj hb
  have hp : 0 < P := by have := h.odd; omega
  refine Prod.ext (block_inj hp h.lowS ha ?_) (Prod.ext (block_inj hp h.lowR hb ?_) ht)
  · apply ((parameter_unit h.hs h.lowS hc).mul
      ((Primes.prime_unit h.hp h.hs h.ps).pow 3)).mul_left_cancel
    exact hu.left.trans ((by rw [ht] : -(r:ZMod s)^4*three x = -(r:ZMod s)^4*three y).trans hv.left.symm)
  apply ((Primes.prime_unit h.hp h.hr h.pr).pow 3).mul_left_cancel
  exact hu.right.trans ((by rw [ht] : -(b:ZMod r)*s^4*three x = -(b:ZMod r)*s^4*three y).trans hv.right.symm)

end BoxMoments.Obstruction
