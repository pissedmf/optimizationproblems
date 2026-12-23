module

public import BoxMoments.Support.Coordinates

/-!
# Finite equations of the generic support

Finite generation and clearing denominators suffice. All the orders
of growth here are fixed before the number of copies is chosen.
-/

@[expose] public section

noncomputable section

open Filter Finset MvPolynomial

namespace BoxMoments.Support

open Asymptotic

variable {ι : Type*} {S : Scale} {E T : Sites ι}

/-- The equation read at a finite index. -/
def specialize (F : MvPolynomial ι S.source) (i : ℕ) :=
  MvPolynomial.map (S.read i) F

theorem coefficient_bound (F : MvPolynomial ι S.source) :
    ∃ b : ℕ, ∀ᶠ i in U, ∀ m, ((specialize F i).coeff m).natAbs ≤ S.N i^b := by
  classical
  choose e he using fun m => Scale.bounds (F.coeff m)
  refine ⟨F.support.sup e,?_⟩
  filter_upwards [(eventually_all_finite F.support.finite_toSet).mpr
    (fun m _ => he m)] with i hi m
  rw [specialize,coeff_map]
  by_cases hm : m ∈ F.support
  · exact (hi m hm).trans (Nat.pow_le_pow_right (Nat.lt_trans Nat.one_pos (S.large i))
      (le_sup hm))
  simp [notMem_support_iff.mp hm]

/-- A height bound uniform in all sites of the translated box. -/
theorem evaluation_bound (h : Bounded S E) (F : MvPolynomial ι S.source) :
    ∃ b : ℕ, ∀ᶠ i in U, ∀ x ∈ E i, (eval x (specialize F i)).natAbs ≤ S.N i^b := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨b,hb⟩ := Scale.bounds c
    exact ⟨b,hb.mono fun i hi x _ => by simpa only [specialize,map_C,eval_C] using hi⟩
  | add F G hf hg =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨a,ha⟩ := hg
    refine ⟨max a b + 1,?_⟩
    filter_upwards [ha,hb] with i hi hj x hx
    have hn := Nat.lt_trans Nat.one_pos (S.large i)
    simp only [specialize,map_add]
    apply (Int.natAbs_add_le ..).trans
    have hb' := (hj x hx).trans (Nat.pow_le_pow_right hn (le_max_right a b))
    have ha' := (hi x hx).trans (Nat.pow_le_pow_right hn (le_max_left a b))
    apply (Nat.add_le_add hb' ha').trans
    rw [← mul_two,pow_succ]
    exact Nat.mul_le_mul_left _ (S.large i)
  | mul_X F j hf =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨a,ha⟩ := h
    refine ⟨b+a,?_⟩
    filter_upwards [ha,hb] with i hi hj x hx
    simp only [specialize,map_mul,map_X,eval_X,Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (hj x hx) (hi x hx j)

variable [Fintype ι]

/-- Choose a finite polynomial family defining the entire ideal. -/
theorem equations (h : Bounded S E) (ht : Within T E) :
    ∃ F : Finset (MvPolynomial ι S.source),
      Ideal.span (MvPolynomial.map S.reduce '' (F : Set (MvPolynomial ι S.source))) =
        h.reading.relations T ∧
      ∀ᶠ i in U, ∀ x ∈ T i, ∀ f ∈ F, eval x (specialize f i) = 0 := by
  classical
  let I := h.reading.relations T
  obtain ⟨G,hG⟩ := Ideal.fg_of_isNoetherianRing I
  change Ideal.span (G : Set (MvPolynomial ι S.ground)) = I at hG
  choose d hd F hF using fun f : MvPolynomial ι S.ground => Scale.polynomial f
  have hs : Ideal.span (MvPolynomial.map S.reduce '' (↑(G.image F) :
      Set (MvPolynomial ι S.source))) = I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      rw [hF]
      exact I.mul_mem_left _ (hG ▸ (Ideal.subset_span hf : f ∈ Ideal.span (G : Set _)))
    · rw [← hG]
      refine Ideal.span_le.mpr fun f hf => ?_
      apply (Ideal.unit_mul_mem_iff_mem _ (IsUnit.map C (isUnit_iff_ne_zero.mpr (hd f)))).mp
      rw [← hF]
      exact Ideal.subset_span ⟨_,mem_image_of_mem _ hf,rfl⟩
  refine ⟨G.image F,hs,?_⟩
  have he (f) (hf : f ∈ G.image F) := (h.vanishes ht f).mp
    (show MvPolynomial.map S.reduce f ∈ I from
      hs ▸ (Ideal.subset_span ⟨f,hf,rfl⟩ :
        MvPolynomial.map S.reduce f ∈ Ideal.span (MvPolynomial.map S.reduce '' (↑(G.image F) :
          Set (MvPolynomial ι S.source)))))
  filter_upwards [(eventually_all_finite (G.image F).finite_toSet).mpr he] with i hi x hx f hf
  exact hi f hf x hx

end BoxMoments.Support
