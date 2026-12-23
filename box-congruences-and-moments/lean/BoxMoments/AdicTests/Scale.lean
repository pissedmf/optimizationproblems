module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Reducing a p-adic inequality to an integral congruence

The radius can be any positive real number. Discreteness gives its
effective integral exponent. A single multiplier then clears the
denominators of the coefficients and the radius simultaneously.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.AdicTests

variable {p : ℕ} [Fact p.Prime] {B : ℝ}

theorem discrete (hB : 0 < B) :
    ∃ k : ℤ, ∀ y : ℚ_[p], ‖y‖ ≤ B ↔ ‖y‖ ≤ (p:ℝ)^k := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨k,hl,hu⟩ := exists_mem_Ico_zpow hB (by exact_mod_cast hp : (1:ℝ) < p)
  exact ⟨k,fun y => ⟨fun h => (Padic.norm_le_pow_iff_norm_lt_pow_add_one y k).mpr
    (h.trans_lt hu),fun h => h.trans hl⟩⟩

theorem clear (s : Finset ℚ_[p]) (hB : 0 < B) :
    ∃ (a : ℚ_[p]) (e : ℕ), (∀ z ∈ s, ‖a*z‖ ≤ 1) ∧
      ∀ y : ℚ_[p], ‖y‖ ≤ B ↔ ‖a*y‖ ≤ (p:ℝ)^(-(e:ℤ)) := by
  obtain ⟨k,hk⟩ := discrete (p := p) hB
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' := zero_lt_one.trans hp
  choose n hn using fun z : ℚ_[p] => pow_unbounded_of_one_lt ‖z‖ hp
  let m := max k.toNat (s.sup n)
  let e := ((m:ℤ) - k).toNat
  have hmk : k ≤ (m:ℤ) := by unfold m; omega
  have he : -(e:ℤ) = -(m:ℤ) + k := by unfold e; omega
  refine ⟨(p:ℚ_[p])^m,e,?_,?_⟩
  · intro z hz
    rw [norm_mul,Padic.norm_p_pow,zpow_neg,zpow_natCast,
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact (hn z).le.trans (pow_le_pow_right₀ hp.le
      ((le_sup (f := n) hz).trans (le_max_right _ _)))
  intro y
  rw [hk,norm_mul,Padic.norm_p_pow,he,zpow_add₀ hp'.ne',mul_le_mul_iff_right₀ (zpow_pos hp' _)]

theorem reduce_iff (z : ℤ_[p]) (e : ℕ) :
    PadicInt.toZModPow e z = 0 ↔ ‖(z : ℚ_[p])‖ ≤ (p:ℝ)^(-(e:ℤ)) := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def]

end BoxMoments.AdicTests
