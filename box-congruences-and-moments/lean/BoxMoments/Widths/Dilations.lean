module

public import BoxMoments.Widths.Pairs

/-!
# A positive proportion of good dilations

Use all multipliers, including zero. At an odd prime, multiplication by
the chosen phase permutes the field, so every unit input is retained
the same number of times. At two there is no restriction.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Widths

variable {p q : ℕ}

def centre (p : ℕ) := Ico (p/3) (2*(p/3))

def retain [NeZero p] (z : ZMod p) :=
  if p = 2 then univ else univ.filter fun k : ZMod p => (k*z).val ∈ centre p

def portion (p : ℕ) := if p = 2 then p else p/3

theorem fraction (hp : p.Prime) : p ≤ 5 * portion p := by
  have := hp.two_le
  unfold portion
  split <;> omega

theorem portion_pos (hp : p.Prime) : 0 < portion p := by
  have := fraction hp
  have := hp.pos
  omega

theorem retain_size [NeZero p] {z : ZMod p} (hz : p ≠ 2 → IsUnit z) :
    (retain z).card = portion p := by
  by_cases he : p = 2
  · simp [retain,he,ZMod.card,portion]
  have hu := hz he
  rw [retain,portion,ite_eq_right he,ite_eq_right he]
  have ht : (centre p).card = p / 3 := by rw [centre,Nat.card_Ico]; omega
  rw [← ht]
  have hb : Function.Bijective (fun k => k*z) :=
    Finite.injective_iff_bijective.mp (fun _ _ h => hu.mul_right_cancel h)
  refine card_bij (fun k _ => (k*z).val) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => hb.1 (ZMod.val_injective _ h)) ?_
  intro i hi
  have hlt : i < p := by have := (mem_Ico.mp hi).2; omega
  obtain ⟨k,hk⟩ := hb.2 (i : ZMod p)
  have hh : (k*z).val = i := (congrArg ZMod.val hk).trans (ZMod.val_natCast_of_lt hlt)
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,hh.symm ▸ hi⟩,hh⟩

abbrev Primes (q : ℕ) := ↥q.primeFactors

theorem prime (p : Primes q) : p.val.Prime := Nat.prime_of_mem_primeFactors p.property

local instance nz (p : Primes q) : NeZero p.val := ⟨(prime p).ne_zero⟩

abbrev Dilations (q : ℕ) := (p : Primes q) → ZMod p.val

def choices (q : ℕ) : Finset (Dilations q) := univ

def proj (p : Primes q) : ZMod q →+* ZMod p.val :=
  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) _

def keep (z : ZMod q) : Finset (Dilations q) :=
  Fintype.piFinset fun p => retain (proj p z)

def kept (q : ℕ) := ∏ p : Primes q, portion p.val

theorem kept_pos (q : ℕ) : 0 < kept q := prod_pos fun p _ => portion_pos (prime p)

theorem keep_sub (z : ZMod q) : keep z ⊆ choices q := subset_univ _

theorem choices_le (q : ℕ) : (choices q).card ≤ 5^q.primeFactors.card * kept q := by
  have h := prod_le_prod (s := univ) (fun p (_ : p ∈ (univ : Finset (Primes q))) =>
    fraction (prime p))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe] at h
  unfold choices Dilations
  rw [card_univ,Fintype.card_pi]
  simp_rw [ZMod.card]
  exact h

def GoodAnchor (z : ZMod q) := ∀ p : Primes q, p.val ≠ 2 → IsUnit (proj p z)

theorem keep_size {z : ZMod q} (h : GoodAnchor z) : (keep z).card = kept q := by
  rw [keep,Fintype.card_piFinset]
  exact prod_congr rfl fun p _ => retain_size (h p)

theorem anchor {z : ZMod q} (hz : IsUnit z) : GoodAnchor z :=
  fun _ _ => hz.map _

theorem double_anchor {z : ZMod q} (hz : IsUnit z) : GoodAnchor (z+z) := by
  intro p hp
  rw [map_add,← two_mul]
  have ht := (ZMod.isUnit_iff_coprime 2 p.val).mpr (Nat.coprime_two_left.mpr
    ((prime p).odd_of_ne_two hp))
  exact (by simpa only [Nat.cast_ofNat] using ht : IsUnit (2:ZMod p.val)).mul (hz.map _)

theorem central {z : ZMod q} {k : Dilations q} (hk : k ∈ keep z) (p : Primes q)
    (hp : p.val ≠ 2) :
    (k p * proj p z).val ∈ centre p.val := by
  have h := Fintype.mem_piFinset.mp hk p
  rw [retain,ite_eq_right hp] at h
  exact (mem_filter.mp h).2

end BoxMoments.Widths
