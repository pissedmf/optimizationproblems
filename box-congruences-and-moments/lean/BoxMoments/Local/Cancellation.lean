module

public import BoxMoments.Local.Factors

/-!
# Cancelling fixed units and exact rational quotients
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {p s i j : ℕ} {c d : ℤ} {x y z w : ℤ × ℤ} {e e' : Entry} {k : Key}

theorem Same.down (h : Same (p^i) z w) (hj : j ≤ i) : Same (p^j) z w := restrict h hj

theorem Same.cancel {a b : ℤ} (h : Same (p^i)
    (Prod.map (a * ·) (b * ·) z) (Prod.map (a * ·) (b * ·) w))
    (hp : p.Prime) (ha : Regular p a) (hb : Regular p b) : Same (p^i) z w := by
  simp only [Same,Prod.map,Int.cast_mul] at h ⊢
  apply ((ha.cast hp i).mul (hb.cast hp i)).mul_left_cancel
  linear_combination h

theorem cancel_fixed (hp : p.Prime) (hc : Regular p c) (hd : Regular p d)
    (hs : Scaled p k e)
    (h : Same (p^i) (Prod.map (leftFactor p k c * ·) (rightFactor p k d * ·) z)
      (Prod.map (leftFactor p k c * ·) (rightFactor p k d * ·) w)) :
    Same (p^i) z w :=
  h.cancel hp ((hs.stripX.pow hp _).mul (hc.pow hp _) hp)
    ((hs.stripY.pow hp _).mul (hd.pow hp _) hp)

theorem Clean.num_regular (hz : Clean c d p s z) (hp : p.Prime) (m n : ℕ) :
    Regular p (psiNum c d p s m n z) :=
  (hz.order.unit.pow hp m).mul (hz.y.pow hp _) hp

theorem Clean.den_regular (hz : Clean c d p s z) (hp : p.Prime) (m n : ℕ) :
    Regular p (psiDen c d p s m n z) :=
  (hz.order.unit.pow hp n).mul (hz.x.pow hp _) hp

theorem ratio_agrees (hp : p.Prime) (hz : Clean c d p s z) (hw : Clean c d p s w)
    (hs : Scaled p k e) (ha : Agree p i z w) (hj : s+j ≤ i)
    (h : Same (p^j) (combined c d p s k e z) (combined c d p s k e' w)) :
    Compatible (p^j) k (e.pair k) (e'.pair k) := by
  refine ⟨hs.unitX.cast hp _, hs.unitY.cast hp _, ?_⟩
  have hxy := ha.down (show j ≤ i by omega)
  have hT := ha.stripped hp hz hw hj
  have hn : (psiNum c d p s k.first k.second w : ZMod (p^j)) =
      psiNum c d p s k.first k.second z := by
    unfold psiNum
    push_cast
    rw [hT,hxy.second]
  have hd : (psiDen c d p s k.first k.second w : ZMod (p^j)) =
      psiDen c d p s k.first k.second z := by
    unfold psiDen
    push_cast
    rw [hT,hxy.first]
  simp only [Same,combined,Int.cast_mul,Int.cast_pow,hn,hd] at h
  apply (((hz.num_regular hp k.first k.second).cast hp j).mul
    ((hz.den_regular hp k.first k.second).cast hp j)).mul_left_cancel
  linear_combination h

theorem rat_cross (hs : Scaled p k e) (ht : Scaled p k e')
    (he : Patch.ratio k.first k.second (e.pair k) = Patch.ratio k.first k.second (e'.pair k)) :
    (e.pair k).1^k.first * (e'.pair k).2^k.second =
      (e'.pair k).1^k.first * (e.pair k).2^k.second := by
  have hn : (e.pair k).2 ≠ 0 := fun h => hs.unitY (h.symm ▸ dvd_zero _)
  have hn' : (e'.pair k).2 ≠ 0 := fun h => ht.unitY (h.symm ▸ dvd_zero _)
  have hh := (div_eq_div_iff (pow_ne_zero k.second (Int.cast_ne_zero (α := ℚ) |>.mpr hn))
    (pow_ne_zero k.second (Int.cast_ne_zero (α := ℚ) |>.mpr hn'))).mp he
  exact_mod_cast hh

theorem psi_agrees (hp : p.Prime) (hs : Scaled p k e) (ht : Scaled p k e')
    (h : Same (p^i) (combined c d p s k e z) (combined c d p s k e' w))
    (he : Patch.ratio k.first k.second (e.pair k) = Patch.ratio k.first k.second (e'.pair k)) :
    PsiEq c d p s k.first k.second i z w := by
  let L := (e.pair k).1^k.first * (e'.pair k).2^k.second
  have hl : Regular p L := (hs.unitX.pow hp _).mul (ht.unitY.pow hp _) hp
  have heq := rat_cross hs ht he
  unfold PsiEq
  apply (hl.cast hp i).mul_left_cancel
  unfold L
  simp only [Same,combined,Int.cast_mul] at h
  simp only [Int.cast_mul]
  have hr : (((e.pair k).1^k.first : ℤ) : ZMod (p^i)) * ↑((e'.pair k).2^k.second) =
      ↑((e'.pair k).1^k.first) * ↑((e.pair k).2^k.second) := by
    rw [← Int.cast_mul,← Int.cast_mul,heq]
  linear_combination h -
    (↑(psiNum c d p s k.first k.second w) * ↑(psiDen c d p s k.first k.second z)) * hr

end BoxMoments.Pairing.Local
