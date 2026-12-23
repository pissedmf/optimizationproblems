module

public import BoxMoments.Obstruction.Margins

/-!
# All three single-cancellation readings in the original order

Reading zero has three parallel cancellations and is excluded.
For each other reading the two outer equations have sign minus.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Triples

def relative (t : Reading) (i j : Index) : ℤ := if sign t i = sign t j then 1 else -1

structure SignedPeriod (p r s : ℕ) (a : Parameters) (t : Reading) (w : Triple) : Prop where
  atP : (law p s r a.1 (relative t 0 1)).Period (p^4) (one w) (two w)
  atR : (law r p s a.2.1 (relative t 1 2)).Period (r^4) (two w) (three w)
  atS : (law s r p a.2.2 (relative t 2 0)).Period (s^4) (three w) (one w)

def next (w : Triple) : Triple := (two w,three w,one w)

theorem next_ne {w : Triple} (hw : w ≠ 0) : next w ≠ 0 :=
  fun he => hw (congrArg (fun x => next (next x)) he)

theorem height_next (w : Triple) : height (next w) = height w := by
  simp [height,next,one,two,three,max_comm,max_left_comm]

variable {P p r s T : ℕ} {a : Parameters}

theorem safe_readings (h₁ : Safe P T p r s a) (h₂ : Safe P T r s p (rotate a))
    (h₃ : Safe P T s p r (rotate (rotate a))) (t : Reading) (ht : t ≠ 0)
    (w : Triple) (hw : w ≠ 0) (he : SignedPeriod p r s a t w) : P^6*T < height w := by
  fin_cases t
  · exact False.elim (ht rfl)
  · rw [← height_next w]
    exact h₂ _ (next_ne hw) ⟨he.atR,he.atS,he.atP⟩
  · rw [← height_next w,← height_next (next w)]
    exact h₃ _ (next_ne (next_ne hw)) ⟨he.atS,he.atP,he.atR⟩
  exact h₁ _ hw ⟨he.atP,he.atR,he.atS⟩

end BoxMoments.Obstruction
