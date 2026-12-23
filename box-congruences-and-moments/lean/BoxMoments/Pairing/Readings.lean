module

public import BoxMoments.Pairing.Rectangle

/-!
# Two readings of one collision

Exchanging the second inputs and negating their phase is an involution.
It preserves the summand after taking absolute values and exchanges
the roles of the two targets.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Pairing

variable {α β G : Type*} [AddCommGroup G]

def target (z : α → G) (u : β → G) (e : α × β) := z e.1 + u e.2

def dual (e : Quad α β) : Quad α β := ((e.1.1,e.2.2),(e.2.1,e.1.2))

theorem involutive : Function.Involutive (dual (α := α) (β := β)) := fun _ => rfl

theorem swap (z : α → G) (u : β → G) (e : Quad α β) :
    target z u e.1 = target z u e.2 ↔ target z (-u) (dual e).1 = target z (-u) (dual e).2 := by
  simp only [target, dual, Pi.neg_apply, ← sub_eq_add_neg]
  exact (sub_eq_sub_iff_add_eq_add).symm

theorem dual_cross [DecidableEq α] [DecidableEq β] (E : Finset (Quad α β))
    (w : α → ℂ) (v : β → ℂ) :
    cross (E.image dual) (pairWeight w v) (pairWeight w v) =
      cross E (pairWeight w v) (pairWeight w v) := by
  rw [cross, cross, sum_image involutive.injective.injOn]
  refine sum_congr rfl fun e _ => ?_
  simp only [dual, pairWeight,norm_mul]
  ring

variable {q : ℕ}

theorem wave_pair (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) [NeZero q] (r : ZMod q) :
    wave (s ×ˢ t) (target z u) (pairWeight w v) r = wave s z w r * wave t u v r := by
  simp only [wave,sum_product,sum_mul_sum,target,pairWeight,add_mul,AddChar.map_add_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [NeZero q]

def moment (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) :=
  meanSq (fun r => wave s z w r * wave t u v r)

theorem moment_eq (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) :
    moment s t z u w v = mass univ (profile (s ×ˢ t) (target z u) (pairWeight w v)) := by
  rw [← energy_identity]
  exact congrArg meanSq (funext (fun r => (wave_pair s t z u w v r).symm))

theorem moment_absolute (s : Finset α) (t : Finset β) (z : α → ZMod q) (u : β → ZMod q)
    (w : α → ℂ) (v : β → ℂ) :
    moment s t z u (absolute w) (absolute v) =
      cross (equalPairs (s ×ˢ t) (target z u)) (pairWeight w v) (pairWeight w v) := by
  rw [moment_eq, ← pair_absolute, absolute_identity, cross_eq_collisions]

theorem moment_mixed (s : Finset α) (t : Finset α) (z u : α → ZMod q) (w v : α → ℂ) :
    moment s t z u w v = mixed ![s,t] ![z,u] ![w,v] := by
  simp [moment,mixed,Fin.prod_univ_two]

theorem pair_weightMass (s : Finset α) (t : Finset α) (w v : α → ℂ) :
    weightMass ![s,t] ![w,v] = mass s w * mass t v := by
  simp [weightMass,Fin.prod_univ_two]

theorem moment_reduction {r : ℕ} [NeZero r] {s : Finset α} {t : Finset β}
    (z : α → ZMod q) (u : β → ZMod q) (z' : α → ZMod r) (u' : β → ZMod r)
    (w : α → ℂ) (v : β → ℂ)
    (h : ∀ x ∈ s ×ˢ t, ∀ y ∈ s ×ˢ t, target z u x = target z u y →
      target z' u' x = target z' u' y) :
    moment s t z u w v ≤ moment s t z' u' (absolute w) (absolute v) := by
  rw [moment_eq, moment_eq, ← pair_absolute]
  exact profile_reduction _ _ _ _ h

theorem split_second {κ : Type*} [DecidableEq κ] {s : Finset α} {t : Finset β}
    (l : β → κ) (z : α → ZMod q) (u : β → ZMod q) (w : α → ℂ) (v : β → ℂ) {K : ℝ}
    (h : ∀ b ∈ t.image l, moment s (fibre t l b) z u w v ≤ K * mass s w * mass (fibre t l b) v) :
    moment s t z u w v ≤ ((t.image l).card : ℝ) * (K * mass s w * mass t v) := by
  have he : moment s t z u w v =
      meanSq (fun r => ∑ b ∈ t.image l, wave s z w r * wave (fibre t l b) u v r) := by
    unfold moment
    simp_rw [← mul_sum, ← wave_split]
  rw [he, mass_split t l v, mul_sum (t.image l) (fun b => mass (fibre t l b) v)]
  exact (meanSq_split (t.image l) (fun b r => wave s z w r * wave (fibre t l b) u v r)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _))

end BoxMoments.Pairing
