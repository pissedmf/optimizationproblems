module

public import BoxMoments.MapSpaces.Taylor
public import BoxMoments.Relative.Orders

/-!
# Restricting a principalized ideal to a curve

After dividing the local generators by an equation for the invertible
ideal, the quotients generate the unit ideal. Their images in the
residue field cannot all vanish. This gives a generator realizing the
smallest order on the curve, even when some generators vanish identically.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pullbacks

open Poles MapSpaces

variable {k F I : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}

structure Principal (P : Place k F) (w : I → WithTop ℤ) (m : ℤ) where
  f : I → localRing P
  unit : Ideal.span (Set.range f) = ⊤
  factor : ∀ i, w i = ↑m + P.v (f i).val

namespace Principal

variable {w : I → WithTop ℤ} {m : ℤ} (G : Principal P w m)

include G in
theorem lower (i) : ↑m ≤ w i := by
  rw [G.factor]
  exact le_add_of_nonneg_right (by simpa only [Place.atLeast,Nat.cast_zero,WithTop.coe_zero]
    using (show P.atLeast 0 (G.f i).val from (G.f i).property))

theorem residue (T : P.Parameter) : ∃ i, Taylor.residue T (G.f i) ≠ 0 := by
  by_contra! h
  have he : Ideal.span (Set.range G.f) ≤ RingHom.ker (Taylor.residue T).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (h i)
  rw [G.unit] at he
  exact RingHom.ker_ne_top _ (top_unique he)

include G in
theorem attained (T : P.Parameter) : ∃ i, w i = ↑m := by
  obtain ⟨i,hi⟩ := G.residue T
  have hn := mt (Taylor.zero_iff T (G.f i)).mpr hi
  rw [Place.atLeast_iff,not_or] at hn
  have hh : P.atLeast 0 (G.f i).val := (G.f i).property
  have hz := (P.atLeast_iff.mp hh).resolve_left hn.1
  refine ⟨i,?_⟩
  rw [G.factor,← P.coe hn.1,show P.ord (G.f i).val = 0 by omega,WithTop.coe_zero,add_zero]

end Principal

end BoxMoments.Pullbacks
