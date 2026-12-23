module

public import BoxMoments.Local.Roots

/-!
# The cleared numerator of the target
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

def num (c d : ℤ) (z : ℤ × ℤ) := c*z.2 + d*z.1

def digit (c d : ℤ) (p s : ℕ) (z : ℤ × ℤ) := strip p s (num c d z)

def Agree (p j : ℕ) (z w : ℤ × ℤ) :=
  (p : ℤ)^j ∣ z.1-w.1 ∧ (p : ℤ)^j ∣ z.2-w.2

structure Clean (c d : ℤ) (p s : ℕ) (z : ℤ × ℤ) : Prop where
  x : Regular p z.1
  y : Regular p z.2
  order : Exact p s (num c d z)

variable {p s i j k : ℕ} {c d : ℤ} {z w : ℤ × ℤ}

theorem Agree.down (h : Agree p i z w) (hj : j ≤ i) : Agree p j z w :=
  ⟨(pow_dvd_pow _ hj).trans h.1,(pow_dvd_pow _ hj).trans h.2⟩

theorem Agree.first (h : Agree p i z w) : (z.1 : ZMod (p^i)) = w.1 :=
  of_dvd _ h.1

theorem Agree.second (h : Agree p i z w) : (z.2 : ZMod (p^i)) = w.2 :=
  of_dvd _ h.2

theorem Agree.numerator (h : Agree p i z w) (c d : ℤ) :
    (p : ℤ)^i ∣ num c d z - num c d w := by
  rw [← cast_eq_iff,num,num]
  push_cast
  rw [h.first,h.second]

theorem Agree.stripped (h : Agree p i z w) (hp : p.Prime)
    (hz : Clean c d p s z) (hw : Clean c d p s w) (hj : s+j ≤ i) :
    (digit c d p s z : ZMod (p^j)) = digit c d p s w := by
  have hn := (h.down hj).numerator c d
  rw [pow_add,← hz.order.restore,← hw.order.restore,← mul_sub] at hn
  exact of_dvd _ ((Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hn)

theorem forward (hp : p.Prime) (hc : Regular p c) (hd : Regular p d)
    (hn : (p : ℤ)^j ∣ num c d z - num c d w)
    (hk : (p : ℤ)^k ∣ z.1-w.1 ∨ (p : ℤ)^k ∣ z.2-w.2) (hj : j ≤ k) :
    Agree p j z w := by
  have he := of_dvd _ hn
  unfold num at he
  push_cast at he
  rcases hk with hx | hy
  · have ha := (pow_dvd_pow (p : ℤ) hj).trans hx
    rw [of_dvd _ ha] at he
    exact ⟨ha,(cast_eq_iff _ _ _ _).mp ((hc.cast hp _).mul_left_cancel (add_right_cancel he))⟩
  · have ha := (pow_dvd_pow (p : ℤ) hj).trans hy
    rw [of_dvd _ ha] at he
    exact ⟨(cast_eq_iff _ _ _ _).mp ((hd.cast hp _).mul_left_cancel (add_left_cancel he)),ha⟩

theorem match_of_agree
    (h : ((p : ℤ)^k ∣ z.1-w.1 ∨ (p : ℤ)^k ∣ z.2-w.2) → Agree p k z w) :
    ResidueMatch (p^k) z w := by
  rw [ResidueMatch,Int.natCast_pow,dvd_sub_comm,dvd_sub_comm (a := (p : ℤ)^k) (b := w.2)]
  exact ⟨fun hx => (h (.inl hx)).2,fun hy => (h (.inr hy)).1⟩

end BoxMoments.Pairing.Local
