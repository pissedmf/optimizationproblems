module

public import BoxMoments.Normalization.Section
public import BoxMoments.Scaling.Maximum

/-!
# Choosing the valuation and normalizing the base parameter

Dominate the local ring at the special prime. The surviving
coordinate and its inverse are both integral. Thus the subsequent
passage to a real order preserves the normalization.
-/

@[expose] public section

noncomputable section

open MvPolynomial IsLocalRing

namespace BoxMoments.Normalization

open Scaling

variable {k J L : Type*} [Field k] [Field L] [Finite J]
  {f : k →+* L} {t : L} {y : J → L}

theorem valuation (hs : RingHom.ker (atVector f t y) ≤ RingHom.ker (axis k J))
    (hy : ∃ j, y j ≠ 0) :
    ∃ V : ValuationSubring L, (∀ a, f a ∈ V) ∧ V.valuation t < 1 ∧
      (∀ j, y j ∈ V) ∧ ∃ j, y j ≠ 0 ∧ (y j)⁻¹ ∈ V := by
  obtain ⟨P,hP,hk,ht,i,hi⟩ := horizontal hs hy
  obtain ⟨V,φ,hφ,hv⟩ := Witness.specialize_at _ P hk
  have he (a) : (φ a:L) = atVector f t y a := DFunLike.congr_fun hφ a
  have hf (a : k) : (φ (C a):L) = f a := by rw [he,atVector,eval₂Hom_C]
  have h₁ (j : J) : (φ (X (some j)):L) = y j := by rw [he,vector_entry]
  refine ⟨V,fun a => (hf a) ▸ (φ (C a)).property,?_,fun j => (h₁ j) ▸ (φ (X (some j))).property,i,?_⟩
  · have he' : (φ (X none):L) = t := by rw [he,vector_zero]
    rw [← hv,RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff] at ht
    rw [← he']
    exact (V.valuation_lt_one_iff _).mp ht
  rw [← hv,RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,
    mem_maximalIdeal,mem_nonunits_iff,not_not] at hi
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hi
  have hh : y i * b = 1 := by
    rw [← h₁]
    exact (congrArg V.subtype hb).trans (map_one _)
  exact ⟨left_ne_zero_of_mul_eq_one hh,by rw [inv_eq_of_mul_eq_one_right hh]; exact b.property⟩

theorem normalize [IsAlgClosed L] (hs : RingHom.ker (atVector f t y) ≤ RingHom.ker (axis k J))
    (hy : ∃ j, y j ≠ 0) (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) :
    ∃ D : Scale L, D.Constants f ∧ D.Exact (t^d) 1 ∧
      (∀ j, D.high (y j) 0) ∧ ∃ j, D.Exact (y j) 0 := by
  obtain ⟨V,hf,hs',hu,i,hi,hi'⟩ := valuation hs hy
  let M : Mark L := ⟨V,t^d,pow_ne_zero _ ht,by
    rw [map_pow]; exact pow_lt_one₀ zero_le hs' hd.ne'⟩
  refine ⟨M.scale,⟨fun a => M.integral (hf a)⟩,⟨M.nonzero,M.marked.1,M.marked.2⟩,
    fun j => M.integral (hu j),i,hi,M.integral (hu i),?_⟩
  rw [neg_zero]
  exact M.integral hi'

end BoxMoments.Normalization
