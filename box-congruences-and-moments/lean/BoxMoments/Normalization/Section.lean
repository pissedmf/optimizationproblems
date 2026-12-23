module

public import BoxMoments.Normalization.Height

/-!
# A nontrivial point of the special fibre

Use a polynomial presentation of the scaled closure. The zero
section is the horizontal prime strictly between the generic
kernel and the origin. The principal ideal theorem supplies a
prime over the parameter at which a scaled coordinate survives.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Normalization

variable {k J L : Type*} [Field k] [Field L]

abbrev Coord (k J : Type*) [Field k] := MvPolynomial (Option J) k

def axis (k J : Type*) [Field k] : Coord k J →+* Polynomial k :=
  eval₂Hom Polynomial.C (fun a => a.elim Polynomial.X (fun _ => 0))

def atVector (f : k →+* L) (t : L) (y : J → L) : Coord k J →+* L :=
  eval₂Hom f (fun a => a.elim t y)

theorem vector_zero (f : k →+* L) (t : L) (y : J → L) :
    atVector f t y (X none) = t := eval₂Hom_X' _ _ _

theorem vector_entry (f : k →+* L) (t : L) (y : J → L) (j : J) :
    atVector f t y (X (some j)) = y j := eval₂Hom_X' _ _ _

theorem axis_parameter : axis k J (X none) = Polynomial.X := eval₂Hom_X' _ _ _

theorem axis_entry (j : J) : axis k J (X (some j)) = 0 := eval₂Hom_X' _ _ _

theorem axis_le : RingHom.ker (axis k J) < RingHom.ker (eval (0 : Option J → k)) := by
  have he : (Polynomial.evalRingHom (0:k)).comp (axis k J) = eval (0 : Option J → k) := by
    apply ringHom_ext
    · intro a
      simp [axis]
    rintro (_|j) <;> simp [axis]
  refine lt_of_le_not_ge ?_ fun h => (Polynomial.X_ne_zero (R := k)) ?_
  · intro q hq
    rw [RingHom.mem_ker,← he,RingHom.comp_apply,RingHom.mem_ker.mp hq,map_zero]
  have hx : X none ∈ RingHom.ker (axis k J) := h (by simp)
  rwa [RingHom.mem_ker,axis_parameter] at hx

theorem coordinate {P : Ideal (Coord k J)} (hp : P < RingHom.ker (eval (0 : Option J → k)))
    (ht : X none ∈ P) : ∃ j, X (some j) ∉ P := by
  by_contra! hh
  let π := Ideal.Quotient.mk P
  have he : ((π.comp C).comp (eval (0 : Option J → k))) = π := by
    apply ringHom_ext
    · intro a; simp
    intro j
    rw [RingHom.comp_apply,eval_X,Pi.zero_apply,map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (by cases j; exact ht; exact hh _)).symm
  refine hp.not_ge fun q hq => Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change π q = 0
  rw [← he,RingHom.comp_apply,RingHom.mem_ker.mp hq,map_zero]

theorem horizontal [Finite J] {f : k →+* L} {t : L} {y : J → L}
    (hs : RingHom.ker (atVector f t y) ≤ RingHom.ker (axis k J)) (hy : ∃ j, y j ≠ 0) :
    ∃ P : Ideal (Coord k J), P.IsPrime ∧ RingHom.ker (atVector f t y) ≤ P ∧
      X none ∈ P ∧ ∃ j, X (some j) ∉ P := by
  have hl : RingHom.ker (atVector f t y) < RingHom.ker (axis k J) := by
    obtain ⟨j,hj⟩ := hy
    refine lt_of_le_not_ge hs fun h => hj ?_
    have hu : X (some j) ∈ RingHom.ker (atVector f t y) := h (axis_entry j)
    rwa [RingHom.mem_ker,vector_entry] at hu
  have := RingHom.ker_isPrime (atVector f t y)
  have := RingHom.ker_isPrime (axis k J)
  have := RingHom.ker_isPrime (eval (0 : Option J → k))
  obtain ⟨Q,hQ,hk,h₁,h₂⟩ := special_fibre hl axis_le (x := X none) (by simp)
  exact ⟨Q,hQ,hk,h₂,coordinate h₁ h₂⟩

end BoxMoments.Normalization
