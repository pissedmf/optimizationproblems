module

public import BoxMoments.Pullbacks.Principal
public import BoxMoments.Pullbacks.Divisor
public import BoxMoments.MapSpaces.Sampling

/-!
# Principalizing the sum of two ideals before restricting

On a curve through the intersection, orders need not commute with a
coefficientwise minimum of divisors. Here the two generators divided by
an equation of the minimum generate the unit ideal at every mark. This
additional geometric fact is what allows the calculation.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pullbacks

open Poles Curve MapSpaces Relative

variable {k F α : Type*} [Field k] [Field F] [Algebra k F]
    {C : Curve k F α} {n : ℕ} {T : Pull n α} {a b : Div n}

def Resolved (C : Curve k F α) (T : Pull n α) (a b : Div n) :=
  ∀ p, Nonempty (Principal (C.place p)
    (fun t : Bool => ↑(T.ord p (if t then a else b))) (T.ord p (a ⊓ b)))

namespace Resolved

variable (h : Resolved C T a b) (L : Uniformizers C)

include h L in
theorem minimum (p : α) :
    T.ord p (a ⊓ b) = min (T.ord p a) (T.ord p b) := by
  obtain ⟨G⟩ := h p
  apply le_antisymm (le_min (T.monotone p inf_le_left) (T.monotone p inf_le_right))
  obtain ⟨t,ht⟩ := G.attained (L p)
  cases t
  · exact min_le_of_right_le (WithTop.coe_injective ht).le
  exact min_le_of_left_le (WithTop.coe_injective ht).le

include h L in
theorem positive_part (ha : 0 ≤ a) (hb : 0 ≤ b) (p : α) :
    T.eff (residual a b) p = T.eff a p - T.eff b p := by
  have h₁ := T.read ha p
  have h₂ := T.read hb p
  rw [T.atPoint,Relative.residual,map_sub,h.minimum L]
  omega

include h L in
theorem degree (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Curve.degree (T.eff (residual a b)) =
      ∑ i, (T.eff a (marks (T.eff a) i) - T.eff b (marks (T.eff a) i)) := by
  rw [sum_marks (T.eff a) (fun p => T.eff a p - T.eff b p)]
  have hs : (T.eff (residual a b)).support ⊆ (T.eff a).support := by
    intro p hp
    rw [Finsupp.mem_support_iff,h.positive_part L ha hb] at hp
    exact Finsupp.mem_support_iff.mpr (by omega)
  rw [full _ hs]
  exact Finset.sum_congr rfl (fun p _ => h.positive_part L ha hb p)

end Resolved

end BoxMoments.Pullbacks
