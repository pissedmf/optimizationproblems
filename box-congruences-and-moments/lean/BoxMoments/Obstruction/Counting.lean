module

public import BoxMoments.Obstruction.Blocks

/-!
# One choice of inputs working for all three orientations

The construction is finite. It suffices that the parameter interval
be larger than three times the number of quotient triples.
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Obstruction

open Periods Finset

variable {P T p r s : ℕ} {E : Finset Parameters} {a : Parameters}

theorem side_card (P : ℕ) : (Side P).card = P-1 := by simp [Side]

theorem count (h : Primes P p r s) (ht : T < P) (he : E ⊆ choices P)
    (hb : ∀ a ∈ E, Bad P T p r s a) : E.card ≤ (P-1)^2 * (2*T+1)^3 := by
  choose! f hn hw hc using hb
  let g (a : Parameters) := (a.2,block P (f a))
  have hp : 0 < P := by have := h.odd; omega
  have hu : Set.MapsTo g (↑E) (↑((Side P ×ˢ Side P) ×ˢ blocks T)) := by
    intro a ha
    exact mem_product.mpr ⟨(mem_product.mp (he ha)).2,(hw a ha).block_mem hp⟩
  have hi : Set.InjOn g (↑E) := by
    rintro ⟨a,b,c⟩ ha ⟨a',b',c'⟩ ha' heq
    obtain ⟨hd,heq⟩ := Prod.mk.inj heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
    obtain ⟨hl,hr⟩ := mem_product.mp (he ha)
    obtain ⟨hu,hv⟩ := mem_product.mp hr
    have hj := Tests.equal h hv (hc _ ha) (hc _ ha') heq
    have hx := hc _ ha'
    rw [← hj] at hx
    have he' := Tests.unique h ht hl (mem_product.mp (he ha')).1 hu (hn _ ha)
      (hw _ ha) (hc _ ha) hx
    exact Prod.ext he' rfl
  refine (card_le_card_of_injOn g hu hi).trans_eq ?_
  rw [card_product,card_product,blocks_card,side_card,sq]

theorem rotate_mem (ha : a ∈ choices P) : rotate a ∈ choices P := by
  obtain ⟨hu,hv⟩ := mem_product.mp ha
  obtain ⟨hv,hw⟩ := mem_product.mp hv
  exact mem_product.mpr ⟨hv,mem_product.mpr ⟨hw,hu⟩⟩

theorem rotate_inj : Function.Injective rotate := by
  intro a b he
  exact congrArg (fun x => rotate (rotate x)) he

theorem count_rot (h : Primes P p r s) (ht : T < P) {f : Parameters → Parameters}
    (hi : Function.Injective f) (hm : ∀ a ∈ choices P, f a ∈ choices P)
    (he : E ⊆ choices P) (hb : ∀ a ∈ E, Bad P T p r s (f a)) :
    E.card ≤ (P-1)^2 * (2*T+1)^3 := by
  rw [← card_image_of_injective E hi]
  apply count h ht
  · intro b h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact hm a (he ha)
  intro b h'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
  exact hb a ha

theorem exists_safe (h : Primes P p r s) (ht : T < P) (hv : 3*(2*T+1)^3 < P-1) :
    ∃ a ∈ choices P, ¬ Bad P T p r s a ∧ ¬ Bad P T r s p (rotate a) ∧
      ¬ Bad P T s p r (rotate (rotate a)) := by
  classical
  let A := (choices P).filter (Bad P T p r s)
  let B := (choices P).filter (fun a => Bad P T r s p (rotate a))
  let C := (choices P).filter (fun a => Bad P T s p r (rotate (rotate a)))
  have ha : A.card ≤ (P-1)^2 * (2*T+1)^3 :=
    count h ht (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have hb : B.card ≤ (P-1)^2 * (2*T+1)^3 :=
    count_rot h.turn ht rotate_inj (fun _ => rotate_mem)
      (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have hc : C.card ≤ (P-1)^2 * (2*T+1)^3 :=
    count_rot h.turn.turn ht (rotate_inj.comp rotate_inj) (fun _ hx => rotate_mem (rotate_mem hx))
      (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have he : (A ∪ (B ∪ C)).card < (choices P).card := by
    have hn : 0 < P-1 := by have := h.odd; omega
    have ht' := Nat.mul_lt_mul_of_pos_left hv (pow_pos hn 2)
    rw [choices,card_product,card_product,side_card]
    refine (card_union_le _ _).trans_lt ((Nat.add_le_add ha
      ((card_union_le _ _).trans (Nat.add_le_add hb hc))).trans_lt ?_)
    convert! ht' using 1 <;> ring
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨a,ha,?_⟩
  simpa only [A,B,C,mem_union,mem_filter,ha,true_and,not_or] using hb

end BoxMoments.Obstruction
