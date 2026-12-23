module

public import BoxMoments.Curves.Transition
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Descent of polynomial parameters

The affine freedom disappears after dividing the differences from two
fixed sites. The parameters and both coordinate polynomials then descend
to the ground field.
-/

@[expose] public section

noncomputable section

open Polynomial Filter

namespace BoxMoments.Curves

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {p q : L[X]} {A B : L[X][X]}

theorem coefficients_down {s : Set L} (hs : s.Infinite)
    (ht : ∀ t ∈ s, t ∈ Set.range (algebraMap K L))
    (he : ∀ t ∈ s, p.eval t ∈ Set.range (algebraMap K L)) :
    ∃ f : K[X], f.map (algebraMap K L) = p := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro n
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let φ := σ.toRingEquiv.toRingHom
  have hm : p.map φ = p := by
    apply eq_of_infinite_eval_eq
    refine hs.mono fun t h => ?_
    have hh := eval_map_apply (p := p) φ t
    rw [show φ t = t from fixes σ (ht t h)] at hh
    exact hh.trans (fixes σ (he t h))
  exact (coeff_map φ n).symm.trans (congrArg (fun f : L[X] => f.coeff n) hm)

theorem normalize_down (hs : (Sites K p q A B).Infinite) (hp : 0 < p.natDegree) :
    ∃ f g : K[X], ∀ t ∈ Sites K p q A B, ∃ z : K,
      algebraMap K L (f.eval z) = p.eval t ∧ algebraMap K L (g.eval z) = q.eval t := by
  obtain ⟨a,ha,b,hb,hne⟩ := hs.nontrivial
  let w (t : L) := (t-a)/(b-a)
  have hn := sub_ne_zero.mpr hne.symm
  have hw (t : L) (ht : t ∈ Sites K p q A B) :
      w t ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨m,c,h⟩ := conjugate σ hs hp
    have hm : m ≠ 0 := by
      rintro rfl
      exact hne (σ.injective (by rw [h a ha,h b hb,zero_mul,zero_mul]))
    unfold w
    rw [_root_.map_div₀,_root_.map_sub,_root_.map_sub,h a ha,h b hb,h t ht]
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
      mul_div_mul_left _ _ hm]
  have hi : Function.Injective w := fun x y he =>
    sub_left_inj.mp ((div_left_inj₀ hn).mp he)
  let H := C (b-a)*X+C a
  have hh (t : L) : H.eval (w t) = t := by
    simp only [H,w,eval_add,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ hn,sub_add_cancel]
  have hd (r : L[X]) (hr : ∀ t ∈ Sites K p q A B, r.eval t ∈ Set.range (algebraMap K L)) :
      ∃ f : K[X], f.map (algebraMap K L) = r.comp H := by
    apply coefficients_down (hs.image hi.injOn)
    · rintro _ ⟨t,ht,rfl⟩
      exact hw t ht
    · rintro _ ⟨t,ht,rfl⟩
      rw [eval_comp,hh]
      exact hr t ht
  obtain ⟨f,hf⟩ := hd p (fun _ h => h.1)
  obtain ⟨g,hg⟩ := hd q (fun _ h => h.2.1)
  refine ⟨f,g,fun t ht => ?_⟩
  obtain ⟨z,hz⟩ := hw _ ht
  refine ⟨z,?_⟩
  rw [← eval_map_apply,← eval_map_apply,hf,hg,hz,eval_comp,eval_comp,hh]
  exact ⟨rfl,rfl⟩

variable {ι : Type*} {W : Ultrafilter ι} {x y : ι → K} {u v : L[X]}

omit [IsGalois K L] in
theorem Resolution.many (R : Resolution u v)
    (hs : Same W (algebraMap K L ∘ x) (algebraMap K L ∘ y) u v) :
    ∀ᶠ i in W, ∃ t ∈ Sites K R.p R.q R.num R.den,
      R.p.eval t = algebraMap K L (x i) ∧ R.q.eval t = algebraMap K L (y i) := by
  filter_upwards [R.recover hs] with i hi
  obtain ⟨hn,he,hf⟩ := hi
  refine ⟨_,?_,he,hf⟩
  rw [Sites,Set.mem_ofPred_eq,he,hf]
  exact ⟨⟨x i,rfl⟩,⟨y i,rfl⟩,hn,(div_mul_cancel₀ _ hn).symm⟩

theorem parametrize [IsAlgClosed L]
    (hs : Same W (algebraMap K L ∘ x) (algebraMap K L ∘ y) u v)
    (hu : 0 < u.natDegree) :
    ∃ f g : K[X], ∀ᶠ i in W, ∃ z : K, f.eval z = x i ∧ g.eval z = y i := by
  obtain ⟨R⟩ := resolve (v := v) (.inl hu)
  have hm := R.many hs
  have hp : 0 < R.p.natDegree := by
    rw [← R.first,natDegree_comp] at hu
    exact Nat.pos_of_mul_pos_right hu
  have hi : (Sites K R.p R.q R.num R.den).Infinite := by
    intro hfin
    have hne : ∀ᶠ i in W, ∀ t ∈ Sites K R.p R.q R.num R.den,
        algebraMap K L (x i) ≠ R.p.eval t := by
      rw [eventually_all_finite hfin]
      intro t _
      have he : aevalAeval u v (C X - C (C (R.p.eval t))) ≠ 0 := by
        rw [_root_.map_sub,aevalAeval_X,aevalAeval_C,aeval_C,sub_ne_zero,algebraMap_eq]
        exact fun h => by rw [h,natDegree_C] at hu; exact lt_irrefl _ hu
      filter_upwards [hs.regular he] with i hh
      simpa only [evalEval_sub,evalEval_C,eval_X,eval_C,Function.comp_apply,sub_ne_zero] using hh
    obtain ⟨i,⟨t,ht,he,_⟩,hf⟩ := (hm.and hne).exists
    exact hf t ht he.symm
  obtain ⟨f,g,hfg⟩ := normalize_down hi hp
  refine ⟨f,g,?_⟩
  filter_upwards [hm] with i h
  obtain ⟨t,ht,he,hf⟩ := h
  obtain ⟨z,hz,hw⟩ := hfg t ht
  exact ⟨z,(algebraMap K L).injective (hz.trans he),(algebraMap K L).injective (hw.trans hf)⟩

end BoxMoments.Curves
