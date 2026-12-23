module

public import BoxMoments.Pullbacks.Principal

/-!
# The order after clearing denominators

Multiplying every generator of the base ideal by a common factor
adds its order to the minimum. The normalized generators live in the
local ring. The minimum is taken over the original rational functions
and ignores those that vanish identically.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pullbacks

open Poles

variable {k F I : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {s : Finset I} {v : I → F} {b m : ℤ}

theorem Principal.shift (T : P.Parameter) (h : ∃ i ∈ s, v i ≠ 0)
    (G : Principal P (fun i : s => P.v (v i.val) + ↑b) m) :
    m = Relative.least P h + b := by
  apply le_antisymm
  · obtain ⟨i,hi,hn,he⟩ := Relative.attained P h
    have hh : ↑m ≤ P.v (v i) + ↑b := G.lower ⟨i,hi⟩
    rw [← P.coe hn,he,← WithTop.coe_add,WithTop.coe_le_coe] at hh
    exact hh
  obtain ⟨i,hi⟩ := G.attained T
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_add,← hi]
  exact add_le_add_left (Relative.least_le P h i.val i.property) _

end BoxMoments.Pullbacks
