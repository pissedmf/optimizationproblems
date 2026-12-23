module

public import BoxMoments.Dimension.Cut
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Prime ideals below a section

The two height arguments used in normalizing an escaping vector.
A chain of two strict specializations suffices for the principal
special-fibre cut, even when the family is not a curve.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.Normalization

variable {R J : Type*} [CommRing R] [IsNoetherianRing R]

theorem below [Fintype J] {M : Ideal R} [M.IsPrime] (g : J → R)
    (h : ∀ j, g j ∈ M) (hd : (Fintype.card J : ℕ∞) < M.height) :
    ∃ P : Ideal R, P.IsPrime ∧ P < M ∧ ∀ j, g j ∈ P := by
  classical
  by_contra! hn
  let S := univ.image g
  have hs : (S.card : ℕ∞) ≤ Fintype.card J :=
    Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
  refine hd.not_ge (le_trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset ?_) hs)
  refine ⟨⟨inferInstance,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  intro Q hQ hl
  by_contra he
  obtain ⟨j,hj⟩ := hn Q hQ.1 (lt_of_le_not_ge hl he)
  exact hj (hQ.2 (Ideal.subset_span (show g j ∈ S from mem_image.mpr ⟨j,mem_univ _,rfl⟩)))

omit [IsNoetherianRing R] in
theorem recover {I P : Ideal R} (h : I ≤ P) :
    Ideal.comap (Ideal.Quotient.mk I) (P.map (Ideal.Quotient.mk I)) = P := by
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,sup_eq_left.mpr h]

omit [IsNoetherianRing R] in
theorem strict_map {I P Q : Ideal R} (hi : I ≤ P) (hp : P < Q) :
    P.map (Ideal.Quotient.mk I) < Q.map (Ideal.Quotient.mk I) := by
  refine lt_of_le_not_ge (Ideal.map_mono hp.le) fun h => hp.not_ge ?_
  have he := Ideal.comap_mono (f := Ideal.Quotient.mk I) h
  rwa [recover hi,recover (hi.trans hp.le)] at he

theorem special_fibre {I P M : Ideal R} [I.IsPrime] [P.IsPrime] [M.IsPrime]
    (h₁ : I < P) (h₂ : P < M) {x : R} (hx : x ∈ M) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q < M ∧ x ∈ Q := by
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hi : RingHom.ker f = I := Ideal.mk_ker
  have hm := h₁.le.trans h₂.le
  have : (I.map f).IsPrime := Ideal.map_isPrime_of_surjective hf hi.le
  have : (P.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (hi.le.trans h₁.le)
  have : (M.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (hi.le.trans hm)
  have hh : 1 < (M.map f).height := by
    have ha := Ideal.height_add_one_le_of_lt_of_isPrime (strict_map (le_refl I) h₁)
    have hb := Ideal.height_add_one_le_of_lt_of_isPrime (strict_map h₁.le h₂)
    have hc : 1 ≤ (P.map f).height := le_trans (le_add_self) ha
    exact lt_of_lt_of_le (show (1:ℕ∞) < 1+1 by norm_num) ((add_le_add_left hc 1).trans hb)
  obtain ⟨Q,hQ,hlt,hmem⟩ := below (M := M.map f) (fun _ : Unit => f x)
    (fun _ => Ideal.mem_map_of_mem f hx) (by simpa using hh)
  refine ⟨Q.comap f,hQ.comap f,?_,?_,hmem ()⟩
  · intro r hr
    exact Ideal.mem_comap.mpr (show f r ∈ Q by
      rw [show f r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr]; exact Q.zero_mem)
  · have hl := Ideal.comap_mono (f := f) hlt.le
    rw [recover hm] at hl
    refine lt_of_le_not_ge hl fun h => hlt.not_ge ?_
    exact Ideal.map_le_iff_le_comap.mpr h

end BoxMoments.Normalization
