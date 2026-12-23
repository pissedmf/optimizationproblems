module

public import BoxMoments.MapSpaces.Divisors
public import BoxMoments.Relative.Minima

/-!
# Cartier pullbacks along a test curve

Work one point at a time, using additivity and preservation of
effectivity for a curve meeting the complement of every prime
in the chosen finite list. No preservation of minima is assumed.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pullbacks

open Relative Poles Curve

variable {α I : Type*} {n : ℕ}

structure Pull (n : ℕ) (α : Type*) where
  ord : α → (Div n →+ ℤ)
  monotone : ∀ p, Monotone (ord p)
  finite : ∀ a, (Function.support fun p => ord p a).Finite

namespace Pull

variable (T : Pull n α) {a b : Div n}

def eff (a : Div n) : α →₀ ℕ :=
  Finsupp.ofSupportFinite (fun p => (T.ord p a).toNat)
    ((T.finite a).subset fun _ hp h => hp (congrArg Int.toNat h))

theorem atPoint (a : Div n) (p : α) : T.eff a p = (T.ord p a).toNat := by
  rw [eff,Finsupp.ofSupportFinite_coe]

theorem nonneg (ha : 0 ≤ a) (p : α) : 0 ≤ T.ord p a := by
  simpa only [map_zero] using T.monotone p ha

theorem read (ha : 0 ≤ a) (p : α) : (T.eff a p : ℤ) = T.ord p a := by
  rw [T.atPoint,Int.toNat_of_nonneg (T.nonneg ha p)]

theorem le (h : a ≤ b) : T.eff a ≤ T.eff b := by
  intro p
  rw [T.atPoint,T.atPoint]
  exact Int.toNat_le_toNat (T.monotone p h)

theorem add (ha : 0 ≤ a) (hb : 0 ≤ b) : T.eff (a+b) = T.eff a + T.eff b := by
  ext p
  apply Nat.cast_injective (R := ℤ)
  rw [T.read (add_nonneg ha hb),map_add,add_apply,Nat.cast_add,T.read ha,T.read hb]

theorem sum (s : Finset I) (f : I → Div n) (h : ∀ i, 0 ≤ f i) :
    T.eff (∑ i ∈ s, f i) = ∑ i ∈ s, T.eff (f i) := by
  ext p
  apply Nat.cast_injective (R := ℤ)
  rw [T.read (sum_nonneg (fun i _ => h i)),map_sum,sum_apply,Nat.cast_sum]
  exact sum_congr rfl (fun i _ => (T.read (h i) p).symm)

theorem scale (N : ℕ) (ha : 0 ≤ a) : T.eff (N • a) = N • T.eff a := by
  ext p
  apply Nat.cast_injective (R := ℤ)
  rw [T.read (smul_nonneg (Nat.zero_le _) ha),map_nsmul,smul_apply,smul_eq_mul,
    Nat.cast_mul,T.read ha,nsmul_eq_mul]

end Pull

end BoxMoments.Pullbacks
