module

public import BoxMoments.Analysis.Energy

/-!
# Profile energy depends only on the relation of equality of targets
-/

@[expose] public section

noncomputable section

open Finset ComplexConjugate

namespace BoxMoments

variable {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem profile_mass_sum (s : Finset α) (z : α → β) (w : α → ℂ) :
    (mass univ (profile s z w) : ℂ) = ∑ x ∈ s, w x * conj (profile s z w (z x)) := by
  rw [← sum_fiberwise s z]
  simp only [mass, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
  refine sum_congr rfl fun t _ => ?_
  conv_lhs => lhs; unfold profile fibre
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem profile_equiv (s : Finset α) (z : α → β) (v : α → γ) (w : α → ℂ)
    (h : ∀ x ∈ s, ∀ y ∈ s, z x = z y ↔ v x = v y) :
    mass univ (profile s z w) = mass univ (profile s v w) := by
  apply Complex.ofReal_injective
  rw [profile_mass_sum,profile_mass_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : fibre s z (z x) = fibre s v (v x) :=
    filter_congr (fun y hy => h y hy x hx)
  rw [profile,profile,he]

end BoxMoments
