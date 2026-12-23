module

public import BoxMoments.Poles.Germ

/-!
# Normalizing one projective block at the chosen valuation

Include the denominator among the coordinates. At least one normalized
entry is one. A coordinate outside the valuation ring forces the
normalized denominator into the maximal ideal.
-/

@[expose] public section

noncomputable section

open Finset IsLocalRing

namespace BoxMoments.Poles

variable {K J : Type*} [Field K] (V : ValuationSubring K)

theorem scale [Fintype J] (a : J → K) :
    ∃ y : Option J → V, (∃ l, y l = 1) ∧ ∀ j, (y (some j) : K) = (y none : K) * a j := by
  let b : Option J → K := fun t => Option.elim t 1 a
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun l => V.valuation (b l)) univ_nonempty
  have hn : b k ≠ 0 := by
    intro he
    have h := hk none (mem_univ _)
    simp [he,b] at h
  have hi (l) : b l * (b k)⁻¹ ∈ V := by
    obtain ⟨u,hu⟩ := (V.valuation_le_iff _ _).mp (hk l (mem_univ _))
    rw [← hu,mul_inv_cancel_right₀ hn]
    exact u.property
  refine ⟨fun l => ⟨_,hi l⟩,⟨k,Subtype.ext (mul_inv_cancel₀ hn)⟩,fun j => ?_⟩
  change a j * (b k)⁻¹ = 1 * (b k)⁻¹ * a j
  rw [one_mul,mul_comm]

theorem denominator {x : K} {s y : V} (h : (y : K) = (s : K)*x) (hx : x ∉ V) :
    residue V s = 0 := by
  rw [residue_eq_zero_iff,mem_maximalIdeal]
  intro hs
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hs
  have hh : (s:K) * v = 1 := congrArg V.subtype hv |>.trans (map_one _)
  apply hx
  have he : x = v.val * y.val := by rw [h,← mul_assoc,mul_comm _ s.val,hh,one_mul]
  rw [he]
  exact (v*y).property

end BoxMoments.Poles
