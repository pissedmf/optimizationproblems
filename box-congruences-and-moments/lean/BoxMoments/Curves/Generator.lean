module

public import BoxMoments.Curves.Poles

/-!
# A polynomial form of Lüroth's theorem

For an intermediate field containing a nonconstant polynomial, choose
a polynomial generator. Its polynomial elements are compositions.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField

namespace BoxMoments.Curves

variable {K : Type*} [Field K] {u f : K[X]} {x : RatFunc K}

theorem inc_ne_const (hf : 0 < f.natDegree) : ¬∃ c, inc K f = RatFunc.C c := by
  rintro ⟨a,h⟩
  rw [← RatFunc.algebraMap_C] at h
  rw [RatFunc.algebraMap_injective K h, natDegree_C] at hf
  exact lt_irrefl _ hf

theorem fraction_for (hx : Transcendental K x) (h : inc K f ∈ K⟮x⟯) :
    ∃ z : RatFunc K, aeval x z.num = inc K f * aeval x z.denom := by
  obtain ⟨z,hz⟩ := (RatFunc.algEquivOfTranscendental x hx).surjective ⟨_,h⟩
  have he := congrArg Subtype.val hz
  rw [RatFunc.algEquivOfTranscendental_apply] at he
  refine ⟨z,(div_eq_iff ?_).mp he⟩
  exact fun ht => hx ⟨z.denom,z.denom_ne_zero,ht⟩

theorem clear_constant {z : RatFunc K}
    (he : aeval x z.num = inc K f * aeval x z.denom) (hd : IsUnit z.denom) :
    ∃ p : K[X], aeval x p = inc K f := by
  obtain ⟨a,ha,h⟩ := Polynomial.isUnit_iff.mp hd
  rw [← h,aeval_C] at he
  refine ⟨z.num * C a⁻¹,?_⟩
  rw [aeval_mul,aeval_C,he,mul_assoc,← _root_.map_mul,mul_inv_cancel₀ ha.ne_zero,
    _root_.map_one,mul_one]

theorem polynomial_generator [IsAlgClosed K] {E : IntermediateField K (RatFunc K)}
    (hf : 0 < f.natDegree) (h : inc K f ∈ E) :
    ∃ q : K[X], 0 < q.natDegree ∧ E = K⟮inc K q⟯ := by
  have hE : E ≠ ⊥ := by
    rintro rfl
    obtain ⟨a,ha⟩ := mem_bot.mp h
    exact inc_ne_const hf ⟨a,ha.symm⟩
  let y := RatFunc.Luroth.generator E
  have hy : E = K⟮y⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hn : ¬∃ c, y = RatFunc.C c := RatFunc.Luroth.generator_ne_C hE
  suffices ∃ q, E = K⟮inc K q⟯ by
    obtain ⟨q,hq⟩ := this
    refine ⟨q,Nat.pos_of_ne_zero fun hd => hE ?_,hq⟩
    rw [hq,eq_C_of_natDegree_eq_zero hd]
    exact le_bot_iff.mp (adjoin_simple_le_iff.mpr (mem_bot.mpr ⟨_,(RatFunc.algebraMap_C _).symm⟩))
  obtain ⟨z,hz⟩ := fraction_for (RatFunc.Luroth.transcendental_generator hE) (hy ▸ h)
  by_cases hd : IsUnit z.denom
  · obtain ⟨p,hp⟩ := clear_constant hz hd
    have hh : 0 < p.natDegree := Nat.pos_of_ne_zero fun h0 => by
      rw [eq_C_of_natDegree_eq_zero h0,aeval_C] at hp
      exact inc_ne_const hf ⟨_,hp.symm⟩
    obtain ⟨q,hq⟩ := poly_of_aeval hh hp
    exact ⟨q,hq.symm ▸ hy⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root z.denom (mt isUnit_iff_degree_eq_zero.mpr hd)
  have hb : z.num.eval a ≠ 0 := by
    intro h0
    obtain ⟨r,s,hc⟩ := z.isCoprime_num_denom
    have hh := congrArg (eval a) hc
    simp [h0,show z.denom.eval a = 0 from ha] at hh
  obtain ⟨q,hq⟩ := pole_at_root (fun h0 => hn ⟨a,h0⟩) ha hb hz
  refine ⟨q,?_⟩
  change inc K q = (y - RatFunc.C a)⁻¹ at hq
  rw [hy,hq]
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · let S := K⟮(y - RatFunc.C a)⁻¹⟯
    have hm := S.inv_mem (mem_adjoin_simple_self K (y - RatFunc.C a)⁻¹)
    rw [inv_inv] at hm
    simpa using S.add_mem hm (show RatFunc.C a ∈ S from S.algebraMap_mem a)
  · let S := K⟮y⟯
    exact S.inv_mem (S.sub_mem (mem_adjoin_simple_self K y) (S.algebraMap_mem a))

theorem compose_of_mem (hu : 0 < u.natDegree) (h : inc K f ∈ K⟮inc K u⟯) :
    ∃ p : K[X], p.comp u = f := by
  obtain ⟨z,hz⟩ := fraction_for (RatFunc.transcendental_of_ne_C _ (inc_ne_const hu)) h
  have hc : IsCoprime (aeval u z.denom) (aeval u z.num) :=
    z.isCoprime_num_denom.symm.map (aeval u).toRingHom
  have hd : aeval u z.denom ∣ aeval u z.num := by
    refine ⟨f,RatFunc.algebraMap_injective K ?_⟩
    unfold inc at hz
    rw [aeval_algebraMap_apply,aeval_algebraMap_apply] at hz
    rw [_root_.map_mul,hz,mul_comm]
  have he : z.denom.natDegree = 0 := by
    have ht := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd hd)
    rw [← comp_eq_aeval,natDegree_comp] at ht
    exact (mul_eq_zero.mp ht).resolve_right hu.ne'
  have hi : IsUnit z.denom := by
    rw [Polynomial.isUnit_iff]
    exact ⟨_,isUnit_iff_ne_zero.mpr (fun h0 => z.denom_ne_zero
      ((eq_C_of_natDegree_eq_zero he).trans (by rw [h0, C_0]))),
      (eq_C_of_natDegree_eq_zero he).symm⟩
  obtain ⟨p,hp⟩ := clear_constant hz hi
  refine ⟨p,RatFunc.algebraMap_injective K ?_⟩
  rw [comp_eq_aeval,← aeval_algebraMap_apply]
  exact hp

end BoxMoments.Curves
