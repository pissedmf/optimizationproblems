module

public import BoxMoments.Local.Marks

/-!
# Local exponents of the two integer budgets
-/

@[expose] public section

noncomputable section

namespace BoxMoments.Pairing.Local

def ord (p n : ℕ) := n.factorization p

variable {p q h a b X Y C : ℕ}

theorem ord_mul (p : ℕ) (hx : 0 < X) (hy : 0 < Y) :
    ord p (X*Y) = ord p X + ord p Y := by
  rw [ord,Nat.factorization_mul hx.ne' hy.ne',add_apply]
  rfl

theorem ord_le (p : ℕ) (hd : h ∣ q) (hq : 0 < q) : ord p h ≤ ord p q :=
  Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hd hq).ne' hq.ne').mpr hd) p

theorem ord_gap (p : ℕ) (hx : 0 < X) (hy : 0 < Y) :
    ord p (X / X.gcd Y) = ord p X - ord p Y := by
  unfold ord
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hx.ne' hy.ne',
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

theorem ord_excess (p : ℕ) (hq : 0 < q) (ha : 0 < a) (hx : 0 < X) (hy : 0 < Y)
    (ht : q ∣ a * (X*Y)) :
    ord p q + ord p (excess q a X Y) = ord p a + ord p X + ord p Y := by
  have he : 0 < excess q a X Y := Nat.div_pos (Nat.le_of_dvd (by positivity) ht) hq
  rw [← ord_mul _ hq he,excess_eq ht,ord_mul _ ha (Nat.mul_pos hx hy),ord_mul _ hx hy,add_assoc]

theorem ord_precision (p : ℕ) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < X) (hy : 0 < Y) (hc : 0 < C) (ht : q ∣ a * (X*Y)) :
    ord p (precision q a b X Y C) =
      ord p b - (ord p a + ord p (excess q a X Y) + ord p C) := by
  have he : 0 < excess q a X Y := Nat.div_pos (Nat.le_of_dvd (by positivity) ht) hq
  rw [precision,ord_gap _ hb (by positivity),ord_mul _ ha (Nat.mul_pos he hc),ord_mul _ he hc,
    add_assoc]

theorem ord_refined (p : ℕ) (hq : 0 < q) (hh : 0 < h) (hx : 0 < X)
    (hy : 0 < Y) (hc : 0 < C) :
    ord p (h * gain q X Y C) = ord p h + (ord p q - (ord p X + ord p Y + ord p C)) := by
  rw [ord_mul _ hh (gain_pos hq),gain,ord_gap _ hq (by positivity),
    ord_mul _ (Nat.mul_pos hx hy) hc,ord_mul _ hx hy]

/-- At one prime, ℓ is the modulus exponent, s and t are the two target
depths, i is the current class depth, u and v are the two leading orders,
δ is their excess, f the fixed loss, g the power-quotient precision and
r the next class depth. -/
structure Levels (ℓ s t i u v δ f g r : ℕ) : Prop where
  lowS : s ≤ i
  lowT : t ≤ i
  lowU : i ≤ u
  lowV : i ≤ v
  high : i ≤ ℓ
  excess : ℓ + δ = s + u + v
  quotient : g = t - (s+δ+f)
  next : r = i + (ℓ-(u+v+f))

structure Active (ℓ s t i u v f g r : ℕ) : Prop where
  tied : 0 < s ∨ 0 < t
  initial : 0 < i
  proper : s < ℓ
  first : u < ℓ
  second : v < ℓ
  known : s + g ≤ i
  quotient : u + v + f + g ≤ i + ℓ
  strict : u + v + f < i + ℓ
  reaches : i < r → u + v + f + r ≤ i + ℓ
  loss : i < r → f < s

theorem activate {ℓ s t i u v δ f g r : ℕ} (hl : Levels ℓ s t i u v δ f g r)
    (ha : 0 < g ∨ i < r) : Active ℓ s t i u v f g r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hl
  constructor <;> omega

end BoxMoments.Pairing.Local
