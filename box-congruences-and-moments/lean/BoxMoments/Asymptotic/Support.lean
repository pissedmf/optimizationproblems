module

public import BoxMoments.Asymptotic.Along

/-!
# A uniform bound for the supporting equations suffices

No bound is imposed on the heights of their coefficients.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BoxMoments.Curves

namespace BoxMoments.Asymptotic

theorem stack_two {D : ℕ} (f : ℕ → Geo[X][X]) (h : ∀ i, Size (f i) D) :
    ∃ P : (ℕ → Geo)[X][X], ∀ i, changeBase (atIndex i) P = f i := by
  choose p hp using fun j : ℕ => stack (fun i => (f i).coeff j) (fun i => (h i).inner j)
  let P := ∑ j ∈ range (D+1), C (p j) * X^j
  refine ⟨P,fun i => ?_⟩
  apply AddMonoidAlgebra.ext
  ext1 n
  rw [changeBase,coe_mapRingHom,coeff_map]
  unfold P
  rw [finsetSum_coeff]
  by_cases hn : n ≤ D
  · rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
      exact hp n i
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
  · rw [coeff_eq_zero_of_natDegree_lt ((h i).outer.trans_lt (lt_of_not_ge hn))]
    have he : (∑ j ∈ range (D+1), (C (p j)*X^j).coeff n) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [he,_root_.map_zero]

def Supported (E : Finset (ℤ × ℤ)) (D : ℕ) :=
  ∃ P : Geo[X][X], P ≠ 0 ∧ Size P D ∧ ∀ z ∈ E, P.evalEval (z.1 : Geo) (z.2 : Geo) = 0

namespace Plane

variable (F : Plane) {D : ℕ}

theorem relation (h : ∀ i, Supported (F.E i) D) :
    ∃ P : F.S.ground[X][X], P ≠ 0 ∧
      ∀ᶠ z : F.Site in F.generic, P.evalEval (F.leftValue z) (F.rightValue z) = 0 := by
  choose f hf hd he using h
  obtain ⟨P,hP⟩ := stack_two f hd
  have hn : changeBase takeLimit P ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := ((bi_zero P).mp h0).exists
    exact hf i ((hP i).symm.trans hi)
  obtain ⟨Q,hq,_,hr⟩ := project_relation F.S.ground hn
  refine ⟨Q,hq,Eventually.of_forall fun z => hr _ _ ?_⟩
  change (changeBase takeLimit P).evalEval (liftInt (F.x z)) (liftInt (F.y z)) = 0
  rw [liftInt_def,liftInt_def,eval_limit,limit_zero]
  filter_upwards [z.property] with i hi
  rw [hP]
  exact he i _ hi

theorem chart (hc : PlaneCount) (h : ∀ i, Supported (F.E i) D) :
    ∃ f g : F.S.ground[X], ∀ᶠ z : F.Site in F.generic,
      ∃ t : F.S.ground, f.eval t = F.leftValue z ∧ g.eval t = F.rightValue z := by
  obtain ⟨P,hp,he⟩ := F.relation h
  exact parameters (AlgebraicClosure F.S.ground) (F.along hc) hp he

end Plane

end BoxMoments.Asymptotic
