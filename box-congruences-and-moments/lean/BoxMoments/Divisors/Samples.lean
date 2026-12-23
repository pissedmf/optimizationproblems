module

public import BoxMoments.Divisors.Normalize

/-!
# One family for each oriented degree pair

The index includes the prime, every available precision and the two input
polynomials. Consequently the clearing factor in the conclusion is uniform
in all these variables.
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments.Pairing.Local BoxMoments.Pairing.Local.Ratio

namespace BoxMoments.Divisors

structure Sample (m n b c : ℕ) where
  p : ℕ
  prime : p.Prime
  f : ℕ
  g : ℕ
  i : ℕ
  j : ℕ
  F : ℤ[X]
  G : ℤ[X]
  h : Conditions p m n f g i j F G
  side : g*c ≤ f*b

namespace Sample

variable {m n b c : ℕ} (a : Sample m n b c)

instance : Fact a.p.Prime := ⟨a.prime⟩

def left : ℤ := (full b c a.F a.G).1
def right : ℤ := (full b c a.F a.G).2
def ratio : ℚ := a.left / (a.right:ℚ)
def u : ℚ := (a.p:ℚ)^a.i
def v : ℚ := (a.p:ℚ)^a.j

theorem left_ne : (a.left:ℚ) ≠ 0 := by
  rw [left,full,Int.cast_mul,Int.cast_pow,Int.cast_pow]
  exact mul_ne_zero (pow_ne_zero _ (exact_nonzero a.h.leadF))
    (pow_ne_zero _ (unit_nonzero a.h.unitG))

theorem right_ne : (a.right:ℚ) ≠ 0 := by
  rw [right,full,Int.cast_mul,Int.cast_pow,Int.cast_pow]
  exact mul_ne_zero (pow_ne_zero _ (exact_nonzero a.h.leadG))
    (pow_ne_zero _ (unit_nonzero a.h.unitF))

theorem ratio_ne : a.ratio ≠ 0 := div_ne_zero a.left_ne a.right_ne
theorem u_ne : a.u ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr a.prime.ne_zero)
theorem v_ne : a.v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr a.prime.ne_zero)

theorem right_norm : padicNorm a.p a.right = padicNorm a.p ((a.p:ℚ)^(a.g*c)) := by
  rw [right,full,Int.cast_mul,padicNorm.mul,
    norm_of_exact (exact_pow a.prime a.h.leadG c),Int.cast_pow,norm_power _ _ b,
    (padicNorm.int_eq_one_iff _).mpr a.h.unitF,one_pow,mul_one]

theorem ratio_small : padicNorm a.p a.ratio ≤ 1 := by
  rw [ratio,padicNorm.div]
  apply div_le_one_of_le₀ _ (padicNorm.nonneg _)
  rw [right_norm]
  apply norm_of_dvd
  exact (pow_dvd_pow _ a.side).trans
    (dvd_mul_of_dvd_left (exact_pow a.prime a.h.leadF b).1 _)

theorem ratio_eq :
    ((a.F.leadingCoeff:ℚ)/a.F.coeff 0)^b =
      a.ratio * ((a.G.leadingCoeff:ℚ)/a.G.coeff 0)^c := by
  have hf := unit_nonzero a.h.unitF
  have hg := unit_nonzero a.h.unitG
  have hv := exact_nonzero a.h.leadG
  simp only [ratio,left,right,full,Int.cast_mul,Int.cast_pow,div_pow]
  field_simp

abbrev first (m n b c : ℕ) := pack m (F (m := m) (n := n) (b := b) (c := c))
abbrev second (m n b c : ℕ) := pack n (G (m := m) (n := n) (b := b) (c := c))

theorem first_coeff : (first m n b c).coeff m a =
    (a.F.leadingCoeff:ℚ)/a.F.coeff 0 := by
  rw [first,pack_coeff (fun a => a.h.first),leadingCoeff,a.h.first]

theorem second_coeff : (second m n b c).coeff n a =
    (a.G.leadingCoeff:ℚ)/a.G.coeff 0 := by
  rw [second,pack_coeff (fun a => a.h.second),leadingCoeff,a.h.second]

theorem family (m n b c : ℕ) :
    Family p m n b c (first m n b c) (second m n b c) ratio u v := by
  have hf (a : Sample m n b c) := a.h.first
  have hg (a : Sample m n b c) := a.h.second
  have hu (a : Sample m n b c) := a.h.unitF
  have hw (a : Sample m n b c) := a.h.unitG
  refine ⟨prime,pack_bound hf,pack_bound hg,pack_small prime hf hu,
    pack_small prime hg hw,?_,?_,?_,ratio_small,?_,?_,ratio_ne,fun a => mul_ne_zero a.u_ne a.v_ne⟩
  · apply within_of_norm prime u_ne (pack_zero hf hu)
    intro k hk a
    rw [pack_coeff hf,norm_of_unit (hu a)]
    exact norm_of_dvd (a.h.highF _ hk)
  · apply within_of_norm prime v_ne
    · rw [coeff_mul]
      simp [first,second,pack_zero hf hu,pack_zero hg hw]
    intro k hk a
    rw [pack_mul hf hg,← Int.cast_mul,
      norm_of_unit ((hu a).mul (hw a) a.prime)]
    exact norm_of_dvd (a.h.highFG _ hk)
  · funext a
    rw [Pi.pow_apply,Pi.mul_apply,Pi.pow_apply,first_coeff,second_coeff]
    exact a.ratio_eq
  · intro a
    rw [u,norm_power]
    exact pow_le_one₀ (padicNorm.nonneg _) (padicNorm.of_nat _)
  · intro a
    rw [v,norm_power]
    exact pow_le_one₀ (padicNorm.nonneg _) (padicNorm.of_nat _)

end Sample
end BoxMoments.Divisors
