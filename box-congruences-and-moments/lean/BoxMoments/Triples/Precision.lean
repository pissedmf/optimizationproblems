module

public import BoxMoments.Moments.Adelic
public import BoxMoments.Moments.Two

/-!
# The last record at the top order

The first index reaching the highest level has a large increment.
This gives both tests in Section 11 using the same order of the inputs.
-/

@[expose] public section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

variable {ι : Type*} {J : Finset ι} {b : ι → ℕ} {a r : ℕ}

def below (J : Finset ι) (b : ι → ℕ) := (J.filter fun i => b i < J.sup b).sup b

def distance (J : Finset ι) (b : ι → ℕ) := J.sup b - below J b

def available (a d r : ℕ) := min a (max r ((a-r) + min (a-r) d))

def budget (J : Finset ι) (b : ι → ℕ) (r : ℕ) := available (J.sup b) (distance J b) r

theorem distance_le (J : Finset ι) (b : ι → ℕ) : distance J b ≤ J.sup b :=
  Nat.sub_le _ _

theorem budget_le (J : Finset ι) (b : ι → ℕ) (r : ℕ) : budget J b r ≤ J.sup b :=
  min_le_left _ _

theorem raw_le (hr : r ≤ J.sup b) : r ≤ budget J b r :=
  le_min hr (le_max_left _ _)

theorem budget_self (J : Finset ι) (b : ι → ℕ) : budget J b (J.sup b) = J.sup b :=
  (budget_le _ _ _).antisymm (raw_le le_rfl)

theorem distance_eq (h : ∀ i ∈ J, b i = J.sup b) : distance J b = J.sup b := by
  have he : (J.filter fun i => b i < J.sup b) = ∅ := by
    ext i
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun hh => hh.2.ne (h i hh.1)
  rw [distance,below,he]; simp

variable [LinearOrder ι]

theorem first_peak (hr : r < J.sup b) :
    ∃ i ∈ J, b i = J.sup b ∧ (earlier J i).sup b ≤ below J b := by
  have hj : J.Nonempty := ne_empty_iff_nonempty.mp (by rintro rfl; simp at hr)
  obtain ⟨u,hu,hm⟩ := exists_mem_eq_sup J hj b
  let T := J.filter (fun i => b i = J.sup b)
  have ht : T.Nonempty := ⟨u,mem_filter.mpr ⟨hu,hm.symm⟩⟩
  let i := T.min' ht
  obtain ⟨hi,he⟩ := mem_filter.mp (min'_mem T ht)
  refine ⟨i,hi,he,Finset.sup_le fun j hj => ?_⟩
  obtain ⟨hj,hl⟩ := mem_filter.mp hj
  have hlt : b j < J.sup b := lt_of_le_of_ne (le_sup hj) (fun hh =>
    hl.not_ge (min'_le T j (mem_filter.mpr ⟨hj,hh⟩)))
  exact le_sup (mem_filter.mpr ⟨hj,hlt⟩)

omit [LinearOrder ι] in
theorem below_lt (ha : 0 < J.sup b) : below J b < J.sup b := by
  have hl : below J b ≤ J.sup b - 1 :=
    Finset.sup_le fun _ hi => Nat.le_sub_one_of_lt (mem_filter.mp hi).2
  omega

theorem budget_precision (J : Finset ι) (b : ι → ℕ) (r : ℕ) :
    budget J b r ≤ precision b r J := by
  by_cases h : r < J.sup b
  · obtain ⟨i,hi,he,hl⟩ := first_peak h
    have ht := below_lt (Nat.zero_le r |>.trans_lt h)
    have hs : min (J.sup b - r) (distance J b) ≤ step b r J i := by
      unfold step level distance
      omega
    have hm : i ∈ records b r J := mem_filter.mpr ⟨hi,by unfold distance at hs; omega⟩
    have hv := sum_steps (initial_through J i) b r
    have hle : b i ≤ (through J i).sup b := le_sup (mem_filter.mpr ⟨hi,le_rfl⟩)
    apply le_trans (min_le_right _ _)
    refine max_le (le_max_left _ _) (le_trans ?_
      ((le_sup (f := score b r J) hm).trans (le_max_right _ _)))
    unfold score
    rw [he] at hle
    exact Nat.add_le_add (by omega) hs
  · exact (budget_le _ _ _).trans ((le_of_not_gt h).trans (le_max_left _ _))

end BoxMoments.Triples
