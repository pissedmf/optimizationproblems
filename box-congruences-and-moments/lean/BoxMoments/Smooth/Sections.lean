module

public import BoxMoments.Smooth.Lifts

/-!
# Restriction to coefficient lines and site planes

A single bound on the bidegrees works for all choices of the other
coordinates, including choices made in earlier steps of interpolation.
-/

@[expose] public section

noncomputable section

open Polynomial Finset BoxMoments.Asymptotic

namespace BoxMoments.Smooth

variable {D E : ℕ} {P Q : Geo[X][X]}

theorem small_scale (a : Geo) (D : ℕ) : Size (C (C a)) D := by
  constructor
  · simp
  · intro j
    rw [coeff_C]
    split <;> simp

theorem small_x : Size (C X) 1 (R := Geo) := by
  constructor
  · simp
  · intro j
    rw [coeff_C]
    split <;> simp

theorem small_y : Size X 1 (R := Geo) := by
  constructor
  · simp
  · intro j
    rw [coeff_X]
    split <;> simp

theorem small_add (h : Size P D) (k : Size Q E) : Size (P+Q) (max D E) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max h.outer k.outer),fun j => ?_⟩
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le_max (h.inner _) (k.inner _))

theorem small_mul (h : Size P D) (k : Size Q E) : Size (P*Q) (D+E) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.outer k.outer),fun j => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h.inner _) (k.inner _))

variable {ι : Type*}

def Sections (P : MvPolynomial ι Geo) (D : ℕ) :=
  ∀ f : ι → Geo[X][X], (∀ k, Size (f k) 1) →
    Size (MvPolynomial.eval₂Hom (C.comp C) f P) D

theorem sections (P : MvPolynomial ι Geo) : ∃ D, Sections P D := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun f _ => ?_⟩
    rw [MvPolynomial.eval₂Hom_C]
    exact small_scale _ _
  | add P Q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    exact ⟨max d e,fun f hf => by rw [_root_.map_add]; exact small_add (hd f hf) (he f hf)⟩
  | mul_X P i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun f hf => ?_⟩
    rw [_root_.map_mul,MvPolynomial.eval₂Hom_X']
    exact small_mul (hd f hf) (hf _)

theorem section_eval (f : ι → Geo[X][X]) (P : MvPolynomial ι Geo) (x y : Geo) :
    (MvPolynomial.eval₂Hom (C.comp C) f P).evalEval x y =
      MvPolynomial.eval (fun i => (f i).evalEval x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C,RingHom.comp_apply,evalEval_C,eval_C]
  | add P Q hp hq => rw [_root_.map_add,evalEval_add,hp,hq,_root_.map_add]
  | mul_X P i hp =>
    rw [_root_.map_mul,evalEval_mul,hp,MvPolynomial.eval₂Hom_X',_root_.map_mul,MvPolynomial.eval_X]

theorem select_line {p : Geo[X]} {s : Finset ℤ} (hn : p ≠ 0)
    (h : p.natDegree < s.card) : ∃ t ∈ s, p.eval (t : Geo) ≠ 0 := by
  classical
  by_contra! he
  have hm : s.image (fun t : ℤ => (t:Geo)) ⊆ p.roots.toFinset := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    rw [Multiset.mem_toFinset,mem_roots hn]
    exact he t ht
  have hc := (card_le_card hm).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ Int.cast_injective] at hc
  exact h.not_ge (hc.trans (card_roots' _))

theorem select_plane {s : Finset (ℤ × ℤ)} (h : ¬ Supported s D)
    (hp : Size P D) (hn : P ≠ 0) :
    ∃ z ∈ s, P.evalEval (z.1:Geo) (z.2:Geo) ≠ 0 := by
  by_contra! he
  exact h ⟨P,hn,hp,he⟩

end BoxMoments.Smooth
