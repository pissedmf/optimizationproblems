module

public import BoxMoments.Ratio.Separation

/-!
# A homogeneous divisibility certificate for the leading ratio

The homogeneous value uses the two leading coefficients after normalizing
the constant terms by cross multiplication. The power of p on the left
is the valuation of the product of ideals in Section 10.3.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local.Ratio

def full {R : Type*} [CommRing R] (b c : ℕ) (F G : R[X]) :=
  (F.leadingCoeff^b * (G.coeff 0)^c, G.leadingCoeff^c * (F.coeff 0)^b)

def Divisibility (m n : ℕ) (P : ℤ[X]) (L : ℕ) : Prop :=
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  ∀ p f g i j : ℕ, p.Prime → ∀ F G : ℤ[X], Conditions p m n f g i j F G →
    (p : ℤ)^(i+j + min (f*b) (g*c) * P.natDegree) ∣
      L * F.leadingCoeff * G.leadingCoeff * hom P (full b c F G).1 (full b c F G).2

/-- Only the integral orientation is needed for root separation. -/
def Oriented (m n : ℕ) (P : ℤ[X]) (L : ℕ) : Prop :=
  let b := n / Nat.gcd n m
  let c := m / Nat.gcd n m
  ∀ p f g i j : ℕ, p.Prime → ∀ F G : ℤ[X], Conditions p m n f g i j F G →
    g*c ≤ f*b →
    (p : ℤ)^(i+j + min (f*b) (g*c) * P.natDegree) ∣
      L * F.leadingCoeff * G.leadingCoeff * hom P (full b c F G).1 (full b c F G).2

theorem Divisibility.oriented {m n : ℕ} {P : ℤ[X]} {L : ℕ} (h : Divisibility m n P L) :
    Oriented m n P L := fun p f g i j hp F G hh _ => h p f g i j hp F G hh

structure Certificate (m n : ℕ) where
  P : ℤ[X]
  Δ : ℕ
  L : ℕ
  positive : 0 < Δ
  scale : 0 < L
  constant : P.coeff 0 ≠ 0
  bezout : Bezout P Δ
  bound : Oriented m n P L

variable {m n b c p f g i j k L : ℕ} {F G P : ℤ[X]}

theorem leading_scale (hf : Exact p f F.leadingCoeff) (hg : Exact p g G.leadingCoeff)
    (he : g*c ≤ f*b) :
    hom P (full b c F G).1 (full b c F G).2 =
      (p : ℤ)^(g*c * P.natDegree) *
        hom P ((p : ℤ)^(f*b-g*c) * (leading p f g b c F G).1) (leading p f g b c F G).2 := by
  rw [pow_mul,← hom_scale]
  congr 1
  · simp only [full,leading]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le he,pow_mul,← mul_assoc _ (_^b),
      ← mul_pow,hf.restore]
  · simp only [full,leading]
    rw [pow_mul (p : ℤ) g c,← mul_assoc,← mul_pow,hg.restore]

theorem leading_regular (hp : p.Prime) (b c : ℕ) (h : Conditions p m n f g i j F G) :
    Regular p (leading p f g b c F G).2 :=
  (h.leadG.unit.pow hp c).mul (h.unitF.pow hp b) hp

theorem leading_hom (hp : p.Prime) (h : Conditions p m n f g i j F G)
    (hl : 0 < L) (he : g*c ≤ f*b) (hk : k+f+g+ord p L ≤ i+j)
    (hd : (p : ℤ)^(i+j + min (f*b) (g*c) * P.natDegree) ∣
      L * F.leadingCoeff * G.leadingCoeff * hom P (full b c F G).1 (full b c F G).2) :
    (p : ℤ)^k ∣ hom P ((p : ℤ)^(f*b-g*c) * (leading p f g b c F G).1)
      (leading p f g b c F G).2 := by
  have hmul := (exact_mul hp ((exact_mul hp (exact_ord hp hl) h.leadF).1) h.leadG).1
  rw [min_eq_right he,leading_scale h.leadF h.leadG he,
    pow_add,mul_left_comm _ ((p : ℤ)^(g*c*P.natDegree)),mul_comm ((p : ℤ)^(i+j)),
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))] at hd
  exact exact_cancel hp hmul ((pow_dvd_pow _ (by omega)).trans hd)

end BoxMoments.Pairing.Local.Ratio
