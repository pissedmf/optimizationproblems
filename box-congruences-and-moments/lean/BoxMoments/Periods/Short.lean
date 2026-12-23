module

public import BoxMoments.Secants.Linear

/-!
# A short direction on a prescribed pair of coordinates

Two sides strictly below the modulus prevent axis solutions. The
volume test only uses the product of the two unrounded side lengths.
-/

@[expose] public section

namespace BoxMoments.Periods

variable {m A B X Y : ℕ}

theorem short_pair (hm : 0 < m) (hx : X < m) (hy : Y < m)
    (hsize : m < (X+1)*(Y+1)) (a b : ℤ)
    (ha : IsUnit (a : ZMod m)) (hb : IsUnit (b : ZMod m)) :
    ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x.natAbs ≤ X ∧ y.natAbs ≤ Y ∧ (m:ℤ) ∣ a*x+b*y := by
  let : NeZero m := ⟨hm.ne'⟩
  let f (w : Fin (X+1) × Fin (Y+1)) := (a:ZMod m)*w.1.val+(b:ZMod m)*w.2.val
  obtain ⟨u,v,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rwa [Fintype.card_prod,ZMod.card,Fintype.card_fin,Fintype.card_fin])
  let x : ℤ := u.1.val - (v.1.val:ℤ)
  let y : ℤ := u.2.val - (v.2.val:ℤ)
  have hu : x.natAbs ≤ X := by unfold x; omega
  have hv : y.natAbs ≤ Y := by unfold y; omega
  have h : (m:ℤ) ∣ a*x+b*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [x,y,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    unfold f at he
    linear_combination he
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hn
    unfold x y at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  refine ⟨x,y,?_,?_,hu,hv,h⟩
  · intro hx'
    rw [hx',mul_zero,zero_add] at h
    exact hne.resolve_left (not_not.mpr hx')
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Secants.cancel hb h) (by omega))
  intro hy'
  rw [hy',mul_zero,add_zero] at h
  exact hne.resolve_right (not_not.mpr hy')
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Secants.cancel ha h) (by omega))

theorem rounded (hA : 0 < A) (hB : 0 < B)
    (hv : m*(A*B) ≤ X*Y) :
    m < (X/A+1)*(Y/B+1) := by
  have h := Nat.mul_lt_mul_of_le_of_lt (Nat.lt_mul_div_succ X hA).le
    (Nat.lt_mul_div_succ Y hB) (Nat.mul_pos hA (Nat.succ_pos _))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (A*B))
  exact hv.trans_lt (h.trans_eq (by ring))

theorem scaled (hA : 0 < A) (hB : 0 < B) (hm : 0 < m)
    (hx : X < m*A) (hy : Y < m*B) (hv : m*(A*B) ≤ X*Y)
    (a b : ℤ) (ha : IsUnit (a : ZMod m)) (hb : IsUnit (b : ZMod m)) :
    ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x.natAbs*A ≤ X ∧ y.natAbs*B ≤ Y ∧ (m:ℤ) ∣ a*x+b*y := by
  obtain ⟨x,y,hn,hn',hs,ht,he⟩ := short_pair hm ((Nat.div_lt_iff_lt_mul hA).mpr hx)
    ((Nat.div_lt_iff_lt_mul hB).mpr hy) (rounded hA hB hv) a b ha hb
  exact ⟨x,y,hn,hn',(Nat.le_div_iff_mul_le hA).mp hs,(Nat.le_div_iff_mul_le hB).mp ht,he⟩

end BoxMoments.Periods
