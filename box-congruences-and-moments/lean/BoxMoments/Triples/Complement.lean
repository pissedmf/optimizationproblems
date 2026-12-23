module

public import BoxMoments.Triples.Precision

/-!
# The precision required of the complementary input

If the full test is stronger than the test on a pair, the two order
constraints determine enough digits of the third input to make up
the difference.
-/

@[expose] public section

open Finset BoxMoments.Adelic

namespace BoxMoments.Triples

abbrev Index := Fin 3

def others (k : Index) := (univ : Finset Index).erase k

theorem other_mem {i k : Index} : i ∈ others k ↔ i ≠ k := by simp [others]

theorem exhausted (i j k : Index) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ u : Index, u = i ∨ u = j ∨ u = k := by
  revert i j k
  decide

theorem other_top {b : Index → ℕ} {k : Index}
    (hk : b k < univ.sup b)
    (ht : ∃ i, ∃ j, i ≠ j ∧ b i = univ.sup b ∧ b j = univ.sup b) :
    ∀ u, u ≠ k → b u = univ.sup b := by
  obtain ⟨i,j,hij,hi,hj⟩ := ht
  have hi' : i ≠ k := fun h => hk.ne (h ▸ hi)
  have hj' : j ≠ k := fun h => hk.ne (h ▸ hj)
  intro u hu
  rcases exhausted i j k hij hi' hj' u with rfl|rfl|rfl
  · exact hi
  · exact hj
  · contradiction

theorem distance_double {b : Index → ℕ} {k : Index}
    (hk : b k < univ.sup b) (ht : ∀ i, i ≠ k → b i = univ.sup b) :
    distance univ b = univ.sup b - b k := by
  have he : (univ.filter fun i => b i < univ.sup b) = {k} := by
    ext i
    rw [mem_singleton,mem_filter]
    exact ⟨fun h => by_contra fun hn => h.2.ne (ht i hn),
      fun h => ⟨mem_univ _,h.symm ▸ hk⟩⟩
  rw [distance,below,he,sup_singleton]

theorem other_sup {b : Index → ℕ} {k : Index} (hk : b k < univ.sup b) :
    (others k).sup b = univ.sup b := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty b
  have hne : i ≠ k := by rintro rfl; exact hk.ne hi.symm
  exact (sup_mono (subset_univ _) (f := b)).antisymm (hi.le.trans (le_sup (other_mem.mpr hne)))

/-- The three ultrametric inequalities between the pair, singleton and total. -/
structure Triangle (c w t : ℕ) : Prop where
  sum : t ≤ max c w
  left : c ≤ max t w
  right : w ≤ max t c

theorem two_top_arithmetic {a w c t : ℕ} (hw : w < a) (hc : c < a)
    (h : Triangle c w t) :
    available a (a-w) t ≤ available a a c + (w-min c t) := by
  unfold available
  obtain ⟨hs,hl,hr⟩ := h
  rcases lt_trichotomy c w with he|he|he
  · have ht : t = w := by omega
    rw [ht]
    omega
  · subst c
    have ht : t ≤ w := by omega
    omega
  · have ht : t = c := by omega
    rw [ht]
    omega

theorem complement {b : Index → ℕ} {k : Index} {c t : ℕ}
    (hc : c ≤ (others k).sup b) (h : Triangle c (b k) t)
    (ht : t < univ.sup b → ∃ i, ∃ j, i ≠ j ∧ b i = univ.sup b ∧ b j = univ.sup b) :
    budget univ b t ≤ budget (others k) b c + (b k - min c t) := by
  have hfull := budget_le univ b t
  have hpair := raw_le hc
  by_cases hw : b k < univ.sup b
  · have he := other_sup hw
    by_cases hsmall : c < univ.sup b
    · have hu := other_top hw (ht (h.sum.trans_lt (max_lt hsmall hw)))
      have hd := distance_double hw hu
      have hp := distance_eq (J := others k) (b := b)
        (fun i hi => (hu i (other_mem.mp hi)).trans he.symm)
      rw [budget,budget,hd,hp,he]
      exact two_top_arithmetic hw hsmall h
    · omega
  · omega

end BoxMoments.Triples
