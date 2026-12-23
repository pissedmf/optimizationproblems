module

public import BoxMoments.LocalHeights.Sum
public import BoxMoments.PathGeometry.Gain
public import BoxMoments.Sections.Comparison

/-!
# The two forms of local precision

In the partial-coefficient case every finite prime is available and
we subtract two ideal orders. For path comparisons a single ideal
suffices on the open where the witnesses do not vanish simultaneously.
-/

@[expose] public section

noncomputable section

open Finset

namespace BoxMoments.LocalHeights

open Geometry Metrics Sections PathGeometry Systems

theorem gain_eq_sub {m : ℕ} {x : ℤ} (hm : 0 < m) (hx : x ≠ 0) :
    gain m x = contact m m.primeFactors - contact (m.gcd x.natAbs) m.primeFactors := by
  rw [gain,contact,contact,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.factorization_gcd hm.ne' (Int.natAbs_pos.mpr hx).ne',Finsupp.inf_apply,
    Nat.cast_sub (min_le_left _ _),sub_mul]

variable {Ω J : Type*} [Fintype J] {f : Ω → J → ℤ} {v : Ω → ℤ}

/-- The metric of the second minimum is used in the denominator. -/
structure Quotient (f : Ω → J → ℤ) (v : Ω → ℤ) where
  first : ℕ → Ω → ℝ
  second : ℕ → Ω → ℝ
  frames : Frames first (fun _ _ => True) f
  added : Frames second (fun _ _ => True) (fun z => extend (f z) (v z))
  effective : Effective (fun p z => first p z / second p z)

def Quotient.metric (D : Quotient f v) := ofEffective D.effective

theorem Quotient.bound (D : Quotient f v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, 0 < gcd (f z) → v z ≠ 0 →
      gain (gcd (f z)) (v z) ≤ Sections.total (D.metric z) + C := by
  obtain ⟨C,hC,h⟩ := difference D.frames D.added D.effective
  refine ⟨C,hC,fun z hm hv => ?_⟩
  rw [gain_eq_sub hm hv,metric,total_effective]
  exact h _ _ (fun _ hp => ⟨Nat.prime_of_mem_primeFactors hp,trivial⟩)

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K r : ℕ}
    {x : Ω → Fin r → ι → ℤ} {c : Ω → Entries Λ → ℤ}

structure Clean (K : ℕ) (x : Ω → Fin r → ι → ℤ) (c : Ω → Entries Λ → ℤ) where
  norm : ℕ → Ω → ℝ
  frames : Frames norm (fun p z => clean K (x z) (c z) p)
    (fun z (j : Fin r × Λ) => evaluate Λ (c z) j.2 (x z j.1))
  effective : Effective norm

def Clean.metric (D : Clean K x c) := ofEffective D.effective

theorem Clean.bound (D : Clean K x c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, localHeight K (x z) (c z) ≤ Sections.total (D.metric z) + C := by
  classical
  obtain ⟨C,hC,he⟩ := lower D.frames D.effective
  refine ⟨C,hC,fun z => ?_⟩
  rw [metric,total_effective,localHeight,← sum_filter]
  apply he
  intro p hp
  obtain ⟨hm,hc⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hm,hc⟩

end BoxMoments.LocalHeights
