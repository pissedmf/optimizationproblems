module

public import BoxMoments.Triangles.Digits

/-!
# Bounding a fibre with an extra fixed digit

Over the smallest prime the first polynomial is nonconstant,
and the span bound makes all of its retained arguments distinct.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter

namespace BoxMoments.Periods.Triangle

open Patch

variable {T : Triangle} {E : Points} {p r s X Y Z G k d : ℕ} {α : ℝ}

theorem fixed_values {P : ℤ[X]} {S : Finset ℤ} (hp : p.Prime)
    (hd : 0 < P.natDegree) (hc : ¬p ∣ P.leadingCoeff.natAbs) (hs : Spread S id p)
    {a : ZMod p} (h : ∀ i ∈ S, (↑(P.eval i) : ZMod p) = a) : S.card ≤ P.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let F := P.map (Int.castRingHom (ZMod p)) - C a
  have hf : F ≠ 0 := by
    intro he
    apply hc
    have hu := congrArg (fun R : (ZMod p)[X] => R.coeff P.natDegree) he
    simp only [F,coeff_sub,coeff_C_of_ne_zero hd.ne',sub_zero,coeff_map,coeff_zero] at hu
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu)
  have hb : F.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le natDegree_map_le (by simp))
  have hr (i : ℤ) (hi : i ∈ S) : (i:ZMod p) ∈ F.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
    unfold F
    rw [eval_sub,eval_C]
    exact sub_eq_zero.mpr ((eval_map_apply (Int.castRingHom (ZMod p)) _).trans (h i hi))
  have he : Set.InjOn (fun i : ℤ => (i:ZMod p)) S := by
    intro i hi j hj hij
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      (by rw [Int.natAbs_natCast]; exact hs j hj i hi))).symm
  exact (card_le_card_of_injOn _ (fun _ hi => hr _ hi) he).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' F).trans hb))

theorem Record.no_mark (U : Record T E d p r s X Y Z) (h : T.Cubes p r s)
    (a : ZMod p) (ha : ∀ t ∈ E, (one t:ZMod p) = a) : False :=
  U.many.not_ge ((fixed_values h.prime U.moves.x (U.clean h).1 U.span
    (fun _ hi => ha _ (U.V.point _ hi))).trans U.V.first)

theorem CubeExtraction.refined (h : CubeExtraction G k d α)
    (ht : T.Cubes p r s) (hn : T.N ≤ G^k) (hs : T.Sites E X Y Z)
    (hv : X*Y*Z*G^4 ≤ p*r*s) (a : ZMod p) (ha : ∀ t ∈ E, (one t:ZMod p) = a) :
    (E.card:ℝ) < (G:ℝ)^α := by
  by_contra! hc
  obtain ⟨U⟩ := h ht hn hs hv hc
  exact U.no_mark ht a ha

end BoxMoments.Periods.Triangle
