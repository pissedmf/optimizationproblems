module

public import BoxMoments.Curves.Generator
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The rational inverse on a polynomial image
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField

namespace BoxMoments.Curves

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem sub_two (φ : A →ₐ[K] B) (x y : A) (P : K[X][X]) :
    φ (aevalAeval x y P) = aevalAeval (φ x) (φ y) P := by
  suffices φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) from DFunLike.congr_fun this P
  apply (aevalAevalEquiv K B).symm.injective
  simp [aevalAevalEquiv_symm_apply]

variable {L : Type*} [Field L] [Algebra K L]

def Express (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] (x y t : L) :=
  ∃ P Q : K[X][X], aevalAeval x y Q ≠ 0 ∧ aevalAeval x y P = t * aevalAeval x y Q

theorem express_of_polynomial {x y : L} (P : K[X][X]) :
    Express K x y (aevalAeval x y P) :=
  ⟨P,1,by simp,by simp⟩

theorem express_of_mem {x y t : L} (h : t ∈ IntermediateField.adjoin K {x,y}) :
    Express K x y t := by
  induction h using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · simpa using (express_of_polynomial (x := z) (y := y) (C X : K[X][X]))
    · obtain rfl := Set.mem_singleton_iff.mp hz
      simpa using (express_of_polynomial (x := x) (y := z) (X : K[X][X]))
  | algebraMap a =>
    simpa using (express_of_polynomial (x := x) (y := y) (C (C a) : K[X][X]))
  | add u v _ _ hu hv =>
    obtain ⟨a,b,hb,he⟩ := hu
    obtain ⟨c,d,hd,hf⟩ := hv
    refine ⟨a*d+b*c,b*d,by rw [_root_.map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_mul,he,hf]
    ring
  | mul u v _ _ hu hv =>
    obtain ⟨a,b,hb,he⟩ := hu
    obtain ⟨c,d,hd,hf⟩ := hv
    refine ⟨a*c,b*d,by rw [_root_.map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [_root_.map_mul,_root_.map_mul,he,hf]
    ring
  | inv u _ hu =>
    obtain ⟨a,b,hb,he⟩ := hu
    by_cases h : u = 0
    · exact ⟨0,1,by simp,by simp [h]⟩
    · exact ⟨b,a,by rw [he]; exact mul_ne_zero h hb,by rw [he,inv_mul_cancel_left₀ h]⟩

structure Resolution (u v : K[X]) where
  p : K[X]
  q : K[X]
  r : K[X]
  num : K[X][X]
  den : K[X][X]
  first : p.comp r = u
  second : q.comp r = v
  moves : 0 < r.natDegree
  regular : aevalAeval u v den ≠ 0
  inverse : aevalAeval u v num = r * aevalAeval u v den

theorem resolve [IsAlgClosed K] {u v : K[X]} (h : 0 < u.natDegree ∨ 0 < v.natDegree) :
    Nonempty (Resolution u v) := by
  let E := IntermediateField.adjoin K {inc K u, inc K v}
  have hu : inc K u ∈ E := IntermediateField.subset_adjoin K _ (by simp)
  have hv : inc K v ∈ E := IntermediateField.subset_adjoin K _ (by simp)
  have hc : ∃ r : K[X], 0 < r.natDegree ∧ E = K⟮inc K r⟯ :=
    h.elim (fun he => polynomial_generator he hu) (fun he => polynomial_generator he hv)
  obtain ⟨r,hr,hE⟩ := hc
  have hm : inc K r ∈ E := hE.symm ▸ mem_adjoin_simple_self K _
  obtain ⟨a,b,hb,ha⟩ := express_of_mem hm
  obtain ⟨p,hp⟩ := compose_of_mem hr (hE ▸ hu)
  obtain ⟨q,hq⟩ := compose_of_mem hr (hE ▸ hv)
  let i := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  refine ⟨⟨p,q,r,a,b,hp,hq,hr,fun hz => hb ?_,RatFunc.algebraMap_injective K ?_⟩⟩
  · change aevalAeval (i u) (i v) b = 0
    rw [← sub_two, hz, _root_.map_zero]
  · change i _ = i _
    rw [_root_.map_mul,sub_two,sub_two]
    exact ha

end BoxMoments.Curves
