module

public import BoxMoments.Normalization.Extension
public import BoxMoments.Normalization.Valuation

/-!
# Normalization of any finite system of coordinates

Subtract the initial values before forming the scaled closure.
Restoring the initial values adds only terms of strictly positive
order. This lets the coordinate list include constants.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace BoxMoments.Normalization.Generic

open Scaling

variable {k σ : Type} [Field k] {I : Ideal (Ring σ k)} {x : σ → k}
  {J : Type*} (G : Generic I x) {d : ℕ}

theorem section_zero (b : J → Ring σ k) (hb : ∀ j, eval x (b j) = 0) (d : ℕ) :
    RingHom.ker (atVector G.constants G.t (fun j => G.t^d * G.a (b j))) ≤
      RingHom.ker (axis k J) := by
  let φ : Coord k J →+* Polynomial (Ring σ k) :=
    eval₂Hom (Polynomial.C.comp C)
      (fun i => i.elim Polynomial.X (fun j => Polynomial.X^d * Polynomial.C (b j)))
  have he : G.f.comp φ = atVector G.constants G.t (fun j => G.t^d * G.a (b j)) := by
    apply ringHom_ext
    · intro a
      unfold φ
      rw [RingHom.comp_apply,eval₂Hom_C,atVector,eval₂Hom_C]
      rfl
    rintro (_|j)
    · unfold φ
      rw [RingHom.comp_apply,eval₂Hom_X',vector_zero]; rfl
    unfold φ
    rw [RingHom.comp_apply,eval₂Hom_X',vector_entry,Option.elim_some,map_mul,map_pow]
    rfl
  have hh : (sectionMap x).comp φ = axis k J := by
    apply ringHom_ext
    · intro a
      unfold φ
      rw [RingHom.comp_apply,eval₂Hom_C,RingHom.comp_apply,axis,eval₂Hom_C]
      change Polynomial.map (eval x) (Polynomial.C (C a)) = _
      rw [Polynomial.map_C,eval_C]
    rintro (_|j)
    · unfold φ
      rw [RingHom.comp_apply,eval₂Hom_X',axis_parameter]; exact Polynomial.map_X _
    unfold φ
    rw [RingHom.comp_apply,eval₂Hom_X',axis_entry,Option.elim_some,map_mul,map_pow]
    change Polynomial.map (eval x) Polynomial.X ^ d * Polynomial.map (eval x) (Polynomial.C (b j)) = _
    rw [Polynomial.map_C,hb,map_zero,mul_zero]
  rw [← he,← hh]
  exact Ideal.comap_mono (f := φ) G.smaller.le

theorem normalized [Finite J] (b : J → Ring σ k)
    (hn : ∃ j, G.a (b j) ≠ G.constants (eval x (b j))) (hd : 0 < d) :
    ∃ D : Scale G.L, D.Constants G.constants ∧ D.Exact (G.t^d) 1 ∧
      (∀ j, D.high (G.t^d * G.a (b j)) 0) ∧ ∃ j, D.Exact (G.t^d * G.a (b j)) 0 := by
  let b' j := b j - C (eval x (b j))
  have he := G.section_zero b' (by simp [b']) d
  have hu : ∃ j, G.t^d * G.a (b' j) ≠ 0 := by
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,mul_ne_zero (pow_ne_zero _ G.nonzero) ?_⟩
    unfold b'
    rw [map_sub]
    exact sub_ne_zero.mpr hj
  obtain ⟨D,hf,ht,hb,i,hi⟩ := normalize he hu G.nonzero hd
  have h₁ (j) : D.high (G.t^d * G.constants (eval x (b j))) 1 :=
    D.lower (D.mul ht.high (hf.high _)) (by simp)
  have h₂ (j) : G.t^d * G.a (b j) =
      G.t^d * G.a (b' j) + G.t^d * G.constants (eval x (b j)) := by
    simp only [b',map_sub,mul_sub,constants,RingHom.comp_apply,sub_add_cancel]
  refine ⟨D,hf,ht,fun j => ?_,i,?_⟩
  · rw [h₂]
    exact D.add (hb _) (D.lower (h₁ _) zero_le_one)
  rw [h₂]
  exact hi.add_more (h₁ _) zero_lt_one

end BoxMoments.Normalization.Generic
