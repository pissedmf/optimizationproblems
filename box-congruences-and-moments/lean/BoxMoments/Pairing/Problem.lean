module

public import BoxMoments.Pairing.Curve

/-!
# A fibre with two residue tests as a patch problem
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace BoxMoments.Pairing

open Patch

def test (i : Fin 2) (x : ℤ) : Form := X i - C x

def problem {q : ℕ} (c d u : ZMod q) (x y : ℤ) (H K h : ℕ) (e : ℤ × ℤ) (F : Points) :
    Problem where
  N := q
  G := curve c d u
  a := x
  b := y
  H := H
  K := K
  E := F
  tests := fun p => [(test 0 e.1,h.factorization p),(test 1 e.2,h.factorization p)]

theorem test_degree (i : Fin 2) (x : ℤ) : (test i x).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_X,totalDegree_C]
  decide

variable {q a b h H K D A : ℕ} {x y : ℤ} {γ : ℝ} {c d u : ZMod q}
  {s t : Finset ℤ} {E F : Points} {e : ℤ × ℤ}

theorem state_inputs (st : State (units q x H) (units q y K) c d a b h s t E)
    (he : e ∈ E) : e.1 ∈ units q x H ∧ e.2 ∈ units q y K :=
  ⟨st.left (mem_product.mp (st.subset he)).1,st.right (mem_product.mp (st.subset he)).2⟩

variable [NeZero q]

theorem problem_valid (ht : Tile c d H K γ)
    (st : State (units q x H) (units q y K) c d a b h s t E)
    (hs : F ⊆ fibre E (phase c d) u) (he : e ∈ F) :
    (problem c d u x y H K h e F).Valid 2 γ := by
  have hf (z) (hz : z ∈ F) := state_inputs st (mem_filter.mp (hs hz)).1
  refine ⟨ht.large,ht.first,ht.second,ht.small,curve_degree _ _ _,?_,?_,?_,?_,?_⟩
  · intro p _
    refine ⟨le_rfl, fun g hg => ?_⟩
    simp only [problem,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> exact test_degree _ _
  · intro z hz
    exact mem_product.mpr ⟨(mem_units.mp (hf z hz).1).1,(mem_units.mp (hf z hz).2).1⟩
  · intro z hz
    exact curve_main (q := q) (mem_units.mp (hf z hz).1).2 (mem_units.mp (hf z hz).2).2
      (mem_filter.mp (hs hz)).2
  · intro z hz
    exact curve_smooth (q := q) ht.full (mem_units.mp (hf z hz).1).2 (mem_units.mp (hf z hz).2).2
      (mem_filter.mp (hs hz)).2
  · intro p _ g hg z hz
    have hh := Int.ofNat_dvd.mpr (Nat.ordProj_dvd h p)
    have hi := mem_product.mp (st.subset (mem_filter.mp (hs he)).1)
    have hj := mem_product.mp (st.subset (mem_filter.mp (hs hz)).1)
    simp only [problem,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp only [satisfies,test,_root_.map_sub,substitute_first,substitute_C,sub_eq_zero,eq_comm]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        (hh.trans (st.first _ hi.1 _ hj.1))
    · simp only [satisfies,test,_root_.map_sub,substitute_second,substitute_C,sub_eq_zero,eq_comm]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        (hh.trans (st.second _ hi.2 _ hj.2))

theorem problem_tests (hh : h ∣ q) (W : (problem c d u x y H K h e F).Piece D A) :
    identityMod h (test 0 e.1) W.P W.Q ∧ identityMod h (test 1 e.2) W.P W.Q := by
  have hp := Nat.pos_of_dvd_of_pos hh (NeZero.pos q)
  constructor
  · apply assemble_identity hp
    intro p hmem
    exact W.localTests p (Nat.primeFactors_mono hh (NeZero.ne q) hmem)
      (test 0 e.1,h.factorization p) (by simp [problem])
  · apply assemble_identity hp
    intro p hmem
    exact W.localTests p (Nat.primeFactors_mono hh (NeZero.ne q) hmem)
      (test 1 e.2,h.factorization p) (by simp [problem])

end BoxMoments.Pairing
