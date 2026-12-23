module

public import BoxMoments.Patches.Discs

/-!
# Keeping a large common class for finitely many tests

A maximal separated set supplies a cover. Iterating the largest-class
bound is enough, so there is no need to choose canonical labels.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace BoxMoments.Patch

variable {α : Type*} {s : Finset α} {d : ℕ}

theorem one_class (R : α → α → Prop)
    (hsym : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hsize : ∀ u ⊆ s, (u : Set α).Pairwise (fun x y => ¬R x y) → u.card ≤ d) :
    ∃ t ⊆ s, s.card ≤ d*t.card ∧ (t : Set α).Pairwise R := by
  classical
  let family := s.powerset.filter (fun u : Finset α => (u : Set α).Pairwise (fun x y => ¬R x y))
  have h0 : ∅ ∈ family := by simp [family]
  obtain ⟨u,hu,hmax⟩ := family.exists_max_image Finset.card ⟨_,h0⟩
  obtain ⟨hu',hsep⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hu'
  let group (x : α) := s.filter fun y => x = y ∨ R x y
  have hsub (x : α) : group x ⊆ s := filter_subset _ _
  have hgood (x : α) : (group x : Set α).Pairwise R := by
    intro y hy z hz hne
    rcases (mem_filter.mp hy).2 with rfl | hy'
    · exact (mem_filter.mp hz).2.resolve_left hne
    rcases (mem_filter.mp hz).2 with rfl | hz'
    · exact hsym _ _ hy'
    · exact htrans _ _ _ (hsym _ _ hy') hz'
  have hcover : s ⊆ u.biUnion group := by
    intro y hy
    rw [mem_biUnion]
    by_contra! h
    have hxy (x : α) (hx : x ∈ u) : x ≠ y ∧ ¬ R x y := by
      have hn := h x hx
      simpa [group,hy] using hn
    have hn : y ∉ u := fun he => (hxy y he).1 rfl
    have hmem : insert y u ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hus), ?_⟩
      rw [coe_insert]
      exact hsep.insert fun x hx _ => ⟨fun he => (hxy x hx).2 (hsym _ _ he), (hxy x hx).2⟩
    have hh := hmax _ hmem
    rw [card_insert_of_notMem hn] at hh
    omega
  rcases u.eq_empty_or_nonempty with he | he
  · have hz : s = ∅ := by simpa [he] using hcover
    exact ⟨∅, empty_subset _, by simp [hz], by simp⟩
  obtain ⟨x,_,hx⟩ := u.exists_max_image (fun i => (group i).card) he
  refine ⟨group x, hsub x, ?_, hgood x⟩
  exact ((card_le_card hcover).trans card_biUnion_le).trans
    ((sum_le_card_nsmul _ _ _ hx).trans (by
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hsize _ hus hsep)))

/-- Cost of requiring an output predicate which persists on all subsets. -/
def Thin (s : Finset α) (C : ℕ) (P : Finset α → Prop) :=
  ∀ t ⊆ s, ∃ u ⊆ t, t.card ≤ C * u.card ∧ ∀ v ⊆ u, P v

namespace Thin

theorem combine {C D : ℕ} {P Q : Finset α → Prop} (h : Thin s C P) (h' : Thin s D Q) :
    Thin s (C*D) fun t => P t ∧ Q t := by
  intro t ht
  obtain ⟨u,hu,hc,hp⟩ := h t ht
  obtain ⟨w,hw,hd,hq⟩ := h' u (hu.trans ht)
  refine ⟨w, hw.trans hu, ?_, fun v hv => ⟨hp v (hv.trans hw), hq v hv⟩⟩
  rw [mul_assoc]
  exact hc.trans (Nat.mul_le_mul_left _ hd)

theorem mono {C D : ℕ} {P Q : Finset α → Prop} (h : Thin s C P)
    (he : C ≤ D) (hp : ∀ u, P u → Q u) : Thin s D Q := by
  intro t ht
  obtain ⟨u,hu,hc,hq⟩ := h t ht
  exact ⟨u,hu,hc.trans (Nat.mul_le_mul_right _ he),fun v hv => hp v (hq v hv)⟩

theorem all {β : Type*} {C : ℕ} (b : Finset β) (P : β → Finset α → Prop)
    (h : ∀ i ∈ b, Thin s C (P i)) : Thin s (C^b.card) (fun t => ∀ i ∈ b, P i t) := by
  classical
  induction b using Finset.induction_on with
  | empty => exact fun t _ => ⟨t, Subset.rfl, by simp, by simp⟩
  | @insert i b hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    refine ((h i (mem_insert_self _ _)).combine
      (ih fun j hj => h _ (mem_insert_of_mem hj))).mono le_rfl ?_
    simpa only [forall_mem_insert] using fun _ h => h

theorem local_test {s : Finset ℤ} {p : ℕ} [Fact p.Prime] {P : ℚ[X]} {B : ℚ}
    (hd : 0 < d) (hP : P.natDegree ≤ d) (hv : ∀ i ∈ s, padicNorm p (P.eval i) ≤ B) :
    Thin s d (fun t => (t : Set ℤ).Pairwise (Joined p P B)) := by
  intro t ht
  obtain ⟨u,hu,hc,h⟩ := one_class (s := t) (d := d) (Joined p P B) (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') fun _ hsub => separated_small hd hP
      (fun _ hi => hv _ (ht (hsub hi)))
  exact ⟨u,hu,hc,fun _ hm => h.mono hm⟩

end Thin

end BoxMoments.Patch
