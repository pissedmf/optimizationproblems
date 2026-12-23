module

public import BoxMoments.Local.Psi

/-!
# Gaining digits when the two degrees differ
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

variable {p s m n i j k r : ℕ} {c d : ℤ} {z w : ℤ × ℤ}

/-- The extra rank is among roots at the first digit. The two-adic input
needs one further digit of the stripped numerator. -/
def Marked (c d : ℤ) (p s m n : ℕ) (z w : ℤ × ℤ) :=
  let x := digit c d p s z
  let y := digit c d p s w
  ((p : ℤ) ∣ x^gap m n - y^gap m n → gap m n ≠ 0 → (p : ℤ) ∣ x-y) ∧
    (p = 2 → 4 ∣ x-y) ∧ (p = 2 → 4 ∣ z.2*w.1 - w.2*z.1)

theorem PsiEq.step (h : PsiEq c d p s m n j z w) (hp : p.Prime)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (hmark : Marked c d p s m n z w)
    (hne : m ≠ n) (hs : (gap m n).factorization p < s)
    (hi : s ≤ j) (ha : Agree p j z w) : (p : ℤ)^(j+1) ∣ num c d z - num c d w := by
  have hd := h.gap_power hp hz hw ha
  have hl := hmark.1 ((dvd_pow_self (p : ℤ) (show j ≠ 0 by omega)).trans hd) (gap_pos hne).ne'
  have ht := lift_digit hp (gap_pos hne).ne' hz.order.unit hl hmark.2.1 hd hs hi
  unfold digit at ht
  rw [mul_sub,hz.order.restore,hw.order.restore] at ht
  exact ht

theorem PsiEq.unequal (h : PsiEq c d p s m n k z w) (hp : p.Prime)
    (hc : Regular p c) (hd : Regular p d)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (hmark : Marked c d p s m n z w)
    (hne : m ≠ n) (hs : (gap m n).factorization p < s)
    (hi : s ≤ i) (ha : Agree p i z w) (hr : r ≤ k) : ResidueMatch (p^r) z w := by
  apply match_of_agree
  intro hone
  rcases le_total r i with hri | hri
  · exact ha.down hri
  have hstep (j : ℕ) (hij : i ≤ j) (hjr : j ≤ r) : Agree p j z w := by
    induction j, hij using Nat.le_induction with
    | base => exact ha
    | succ j hij ih =>
      have hj := (Nat.le_succ j).trans hjr
      have hn := (h.down (hj.trans hr)).step hp hz hw hmark hne hs (hi.trans hij) (ih hj)
      exact forward hp hc hd hn hone hjr
  exact hstep r hri le_rfl

theorem PsiEq.equal (h : PsiEq c d p s 1 1 k z w) (hp : p.Prime)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (hmark : Marked c d p s 1 1 z w)
    (hi : 0 < i) (ha : Agree p i z w) (hr : r + (2 : ℕ).factorization p ≤ k) :
    ResidueMatch (p^r) z w := by
  have hh : (p : ℤ) ∣ z.2*w.1 - w.2*z.1 := by
    have hl := ha.down (show 1 ≤ i from hi)
    have hm : (p : ℤ)^1 ∣ z.2*w.1 - w.2*z.1 := by
      rw [← cast_eq_iff,Int.cast_mul,Int.cast_mul,hl.first,hl.second]
    simpa using hm
  have he := lift_power hp (by decide : (2 : ℕ) ≠ 0) (hz.y.mul hw.x hp) hh hmark.2.2
    (h.square hp hz hw) hr
  have he' := of_dvd _ he
  rw [Int.cast_mul,Int.cast_mul] at he'
  apply match_of_agree
  rintro (hx | hy)
  · rw [of_dvd _ hx] at he'
    exact ⟨hx,(cast_eq_iff _ _ _ _).mp ((hw.x.cast hp r).mul_right_cancel he')⟩
  · rw [of_dvd _ hy] at he'
    exact ⟨(cast_eq_iff _ _ _ _).mp ((hw.y.cast hp r).mul_left_cancel he').symm,hy⟩

theorem PsiEq.recover (h : PsiEq c d p s m n k z w) (hp : p.Prime)
    (hc : Regular p c) (hd : Regular p d)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (hmark : Marked c d p s m n z w)
    (hmn : m.Coprime n) (hs : (gap m n).factorization p < s)
    (hi : s ≤ i) (ha : Agree p i z w) (hr : r + (2 : ℕ).factorization p ≤ k) :
    ResidueMatch (p^r) z w := by
  rcases eq_or_ne m n with hne | hne
  · subst n
    have hm := (Nat.coprime_self _).mp hmn
    subst m
    exact h.equal hp hz hw hmark (by omega) ha hr
  · exact h.unequal hp hc hd hz hw hmark hne hs hi ha (by omega)

end BoxMoments.Pairing.Local
