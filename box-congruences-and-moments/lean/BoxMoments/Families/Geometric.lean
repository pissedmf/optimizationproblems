module

public import BoxMoments.Families.Density

/-!
# Geometric integrality of the affine family

After extending scalars, project a polynomial not in the extended ideal
onto a basis coefficient outside the original ideal. Two such coefficients
can be kept nonzero at the same rational point.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Module

namespace BoxMoments.Families

open Asymptotic Geometry LocalHeights

variable {σ L : Type*} [Field L] [Algebra ℚ L] {I : Ideal (MvPolynomial σ ℚ)}

theorem separate {p : MvPolynomial σ L}
    (hp : p ∉ I.map (map (algebraMap ℚ L))) : ∃ u : L →ₗ[ℚ] ℚ, component u p ∉ I := by
  let : Infinite L := Infinite.of_injective _ (algebraMap ℚ L).injective
  let B := Free.chooseBasis ℚ L
  obtain ⟨s,h⟩ := expand B p
  by_contra! hn
  have he : p = ∑ i ∈ s, map (algebraMap ℚ L) (component (B.coord i) p) * C (B i) := by
    apply MvPolynomial.funext
    intro x
    rw [h,map_sum]
    exact sum_congr rfl fun i _ => by rw [_root_.map_mul,eval_C,eval_map]; rfl
  apply hp
  rw [he]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hn _))

theorem lifted_vanishes {x : σ → ℚ} (hx : I ≤ RingHom.ker (eval x)) :
    I.map (map (algebraMap ℚ L)) ≤ RingHom.ker (eval (algebraMap ℚ L ∘ x)) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  rw [Ideal.mem_comap,RingHom.mem_ker,← map_eval,RingHom.mem_ker.mp (hx hp),map_zero]

theorem geometric [hI : I.IsPrime] (h : RationallyDense I) :
    (I.map (map (algebraMap ℚ L))).IsPrime := by
  constructor
  · obtain ⟨x,hx,_⟩ := h _ hI.one_notMem
    intro ht
    have he := lifted_vanishes (L := L) hx
    rw [ht] at he
    have hf := RingHom.mem_ker.mp (he (show (1 : MvPolynomial σ L) ∈ ⊤ from trivial))
    rw [map_one] at hf
    exact one_ne_zero hf
  intro p q hpq
  by_contra! hn
  obtain ⟨u,hu⟩ := separate hn.1
  obtain ⟨v,hv⟩ := separate hn.2
  obtain ⟨x,hx,he⟩ := h (component u p * component v q)
    (fun hh => (hI.mem_or_mem hh).elim hu hv)
  have ht := RingHom.mem_ker.mp (lifted_vanishes hx hpq)
  rw [_root_.map_mul] at ht
  rw [_root_.map_mul,read_component,read_component] at he
  rcases mul_eq_zero.mp ht with a|a
  · exact he (by rw [a,map_zero,zero_mul])
  exact he (by rw [a,map_zero,mul_zero])

theorem integral {S : Scale} {ι : Type*} [Finite ι] (V : Fibre S ι) (P : Parameters S)
    (r : ℕ) (κ : Type*) [Finite κ] :
    ((relations V P r κ).map (map (algebraMap ℚ L))).IsPrime :=
  geometric (dense V P r κ)

end BoxMoments.Families
