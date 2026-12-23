module

public import BoxMoments.Triples.Amount

/-!
# Four signed readings and the three ways to pair them

Reading zero uses positive signs. The remaining readings each flip
one input. Two distinct readings differ by one flip up to reversal.
-/

@[expose] public section

open Finset

namespace BoxMoments.Triples

abbrev Reading := Fin 4

def sign (r : Reading) (i : Index) := decide (r.val = i.val + 1)

def mate (i : Index) (r : Reading) : Reading :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]] i r

theorem mate_ne (i : Index) (r : Reading) : mate i r ≠ r := by
  revert i r
  decide

theorem mate_mate (i : Index) (r : Reading) : mate i (mate i r) = r := by
  revert i r
  decide

theorem mate_exists (r s : Reading) (h : r ≠ s) : ∃ i, mate i r = s := by
  revert r s
  decide

theorem distinct_pairs (i j : Index) (h : i ≠ j) (r s : Reading) :
    ∃ u : Reading, u ≠ r ∧ u ≠ mate i r ∧ u ≠ s ∧ u ≠ mate j s := by
  revert i j h r s
  decide

def highest (b : Index → ℕ) := univ.sup b
def tops (b : Index → ℕ) := univ.filter fun i => b i = highest b

@[simp] theorem mem_tops {i : Index} {b : Index → ℕ} : i ∈ tops b ↔ b i = highest b := by
  simp [tops]

def deficit (b : Index → ℕ) (t : ℕ) := highest b - budget univ b t

def fee (b : Index → ℕ) :=
  if 3 ≤ highest b then
    if (tops b).card = 2 then 2 * highest b / 3
    else if (tops b).card = 3 then highest b / 3 else 0
  else 0

def forbidden (b : Index → ℕ) :=
  if 3 ≤ highest b then
    if (tops b).card = 2 then 2 else if (tops b).card = 3 then 1 else 0
  else 0

/-- A positive depth forces a tie. The valuation of the sum of the
two copies of input i is exact up to δ digits. -/
structure Separated (b : Index → ℕ) (t : Reading → ℕ) (δ : ℕ) : Prop where
  le : ∀ r, t r ≤ highest b
  tie : ∀ r, t r < highest b → ∃ i, ∃ j, i ≠ j ∧ b i = highest b ∧ b j = highest b
  flip : ∀ i r, b i ≤ max (t r) (t (mate i r)) + δ

def bad (b : Index → ℕ) (t : Reading → ℕ) (δ : ℕ) :=
  univ.filter fun r => δ < deficit b (t r)

variable {b : Index → ℕ} {t : Reading → ℕ} {δ : ℕ} {r s : Reading} {i : Index}

@[simp] theorem mem_bad : r ∈ bad b t δ ↔ δ < deficit b (t r) := by simp [bad]

theorem fee_le (b : Index → ℕ) : fee b ≤ highest b := by
  unfold fee
  split_ifs <;> omega

theorem deficit_le (b : Index → ℕ) {t : ℕ} (ht : t ≤ highest b) :
    deficit b t ≤ highest b - t := Nat.sub_le_sub_left (raw_le ht) _

theorem active_top (h : Separated b t δ) (hr : r ∈ bad b t δ) :
    3 ≤ highest b ∧ (tops b).card ≥ 2 := by
  have he := (mem_bad.mp hr).trans_le (deficit_le b (h.le r))
  obtain ⟨i,j,hij,hi,hj⟩ := h.tie r (by omega)
  have hus : ({i,j} : Finset Index) ⊆ tops b :=
    insert_subset (mem_tops.mpr hi) (singleton_subset_iff.mpr (mem_tops.mpr hj))
  refine ⟨?_,by simpa [hij] using card_le_card hus⟩
  by_contra! hl
  have heq := budget_small (J := univ) (b := b) (Nat.le_of_lt_succ hl) (t r)
  have hd := mem_bad.mp hr
  rw [deficit,highest,heq,Nat.sub_self] at hd
  omega

theorem tops_pair (hc : (tops b).card = 2) :
    ∃ k, tops b = others k := by
  have hj : (univ \ tops b).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc]
  obtain ⟨k,hk⟩ := card_eq_one.mp hj
  refine ⟨k,?_⟩
  ext i
  have hi := Finset.ext_iff.mp hk i
  simp only [mem_sdiff,mem_univ,true_and,mem_singleton] at hi
  rw [other_mem]
  exact (not_iff_not.mp (by simpa only [ne_eq,not_not] using hi))

theorem absent (h : Separated b t δ) (hr : r ∈ bad b t δ) (hs : mate i r ∈ bad b t δ) :
    i ∉ tops b := by
  have h1 := (mem_bad.mp hr).trans_le (deficit_le b (h.le r))
  have h2 := (mem_bad.mp hs).trans_le (deficit_le b (h.le _))
  have hf := h.flip i r
  intro hi
  rw [mem_tops.mp hi] at hf
  omega

theorem bad_pair (h : Separated b t δ) (hr : r ∈ bad b t δ) (he : tops b = others i) :
    bad b t δ ⊆ {r,mate i r} := by
  intro s hs
  rcases eq_or_ne r s with rfl|hn
  · simp
  obtain ⟨j,hj⟩ := mate_exists r s hn
  have hne := absent h hr (hj.symm ▸ hs)
  rw [he,other_mem,not_ne_iff] at hne
  subst j
  exact mem_insert_of_mem (mem_singleton.mpr hj.symm)

theorem bad_single (h : Separated b t δ) (hr : r ∈ bad b t δ) (he : tops b = univ) :
    bad b t δ ⊆ {r} := by
  intro s hs
  by_contra hn
  obtain ⟨i,hi⟩ := mate_exists r s (fun heq => hn (mem_singleton.mpr heq.symm))
  exact absent (i := i) h hr (by rwa [hi]) (by rw [he]; exact mem_univ _)

end BoxMoments.Triples
